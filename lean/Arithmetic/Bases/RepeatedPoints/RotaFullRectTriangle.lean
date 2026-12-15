import Arithmetic.Bases.RepeatedPoints.RotaFullRectDonors

/-!
# Three swaps in a sparse deficiency screen

Two indices from the joint donor set suffice. Each index excludes at
most 1 + 3d choices of the other by girth. Counting the two directions
together gives a pair satisfying every exchange requirement.
-/
noncomputable section
namespace Rota.Girth.Rect
open Set Matroid Pivot Route
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V B : ι → ι → α} {P Q : ι → ι → Prop} {n d b : ℕ}
    {i j k l m a r s t : ι} {S T E A C : Set ι} {H Δ : Set α} {x y z : α}
    {o : Option ι}

variable [Fintype α] [Fintype ι]

namespace Room

variable (h : Room M c p P B Δ A C n d b)
include h

lemma transfer {D : ι → ι → α} (hX : Optimum M c p D Q X)
    (hi : i ∈ outside M Q X j k) (ho : p (X i j) ∉ seen p X k) : Moved M c p D Q X i j k := by
  let Y := turn X i j k
  have hy : Layout c Y := turn_layout hX.layout _ _ _
  have hf : fixes D Q Y := turn_fixes hX.fixed hi.2.2.1 hi.2.2.2
  have hcl : Clean p Y := hX.clean.turn_clean (h.not_seen hi.2.1) ho
  have hmax := hX.max Y hy hcl hf
  have hs := score_turn M X i (h.outside_ne hi)
  have hj : rk M (col Y j) = rk M (col X j) + 1 := by
    have hr : rk M (col X j) = rk M (rest X j i) :=
      (congrArg (rk M) (col_eq_insert X j i)).trans (rank_mem hi.1)
    have ho : X i k ∉ face M X j i := (active_closure hi.1) ▸ hi.2.1
    rw [hr, turn_col_left hX.layout]
    exact rank_out (h.every _) ho
  have ht : rk M (col Y k) + 1 ≤ rk M (col X k) := by
    change Pivot.score M Y + _ + _ = _ + rk M (col Y j) + rk M (col Y k) at hs
    omega
  have hn : ¬ active M X k i := by
    intro he
    have hp : rk M (col X k) = rk M (rest X k i) :=
      (congrArg (rk M) (col_eq_insert X k i)).trans (rank_mem he)
    have hlo : rk M (rest X k i) ≤ rk M (col Y k) := by
      rw [turn_col_right hX.layout, ← ENat.coe_le_coe, eRk_cast, eRk_cast]
      exact M.eRk_mono (Set.subset_insert _ _)
    omega
  have hr : rk M (col X k) = rk M (rest X k i) + 1 :=
    (congrArg (rk M) (col_eq_insert X k i)).trans (rank_out (h.every _) hn)
  have hb : X i j ∈ face M X k i := by
    by_contra ho
    have he : rk M (col Y k) = rk M (rest X k i) + 1 :=
      (congrArg (rk M) (turn_col_right hX.layout i j k)).trans (rank_out (h.every _) ho)
    omega
  have hr' : rk M (col Y k) = rk M (rest X k i) :=
    (congrArg (rk M) (turn_col_right hX.layout i j k)).trans (rank_mem hb)
  have he : Pivot.score M X = Pivot.score M Y := by
    change Pivot.score M Y + _ + _ = _ + rk M (col Y j) + rk M (col Y k) at hs
    omega
  exact ⟨hX, ⟨hy, hcl, hf, fun Z hz hc hfix ↦ (hX.max Z hz hc hfix).trans_eq he⟩, hn, hb⟩

lemma triangle (hX : Optimum M c p X Q X) (hkm : k ≠ m)
    (hk : i ∈ outside M Q X j k) (hm : i ∈ outside M Q X j m)
    (hc : p (X i j) ∉ seen p X k) (hs : p (X i m) ∉ seen p X k) (he : p (X l k) ∉ seen p X m)
    (hli : l ≠ i) (hfk : ¬ Q l k) (hfm : ¬ Q l m)
    (ha : active M (turn X i j k) k l)
    (h₁ : X l m ∉ face M X k i) (h₂ : X i k ∉ face M X m l)
    (h₃ : X l k ∉ face M X m i) : False := by
  have hjk := h.outside_ne hk
  have hjm := h.outside_ne hm
  have ht := h.transfer hX hk hc
  have hl : l ∈ outside M Q (turn X i j k) k m := by
    refine ⟨ha, ?_, hfk, hfm⟩
    rw [ht.span, turn_row hli]
    exact h₁
  have ho : p (turn X i j k l k) ∉ seen p (turn X i j k) m := by
    rw [turn_row hli,seen_eq,turn_col hjm.symm hkm.symm,← seen_eq]
    exact he
  have hu := h.transfer ht.after hl ho
  have hi : i ∈ outside M Q (turn (turn X i j k) l k m) m j := by
    refine ⟨hu.cross hli.symm ?_, ?_, hm.2.2.2, hk.2.2.1⟩
    · unfold face
      rw [turn_row hli, turn_rest hX.layout]
      exact h₃
    · rw [hu.span, turn_row hli.symm, turn_left, face,
        turn_rest_other hjm.symm hkm.symm]
      exact h₂
  have hlast : p (turn (turn X i j k) l k m i m) ∉
      seen p (turn (turn X i j k) l k m) j := by
    rw [turn_row hli.symm,turn_other hjm.symm hkm.symm,seen_eq,turn_col hjk hjm,
      turn_col_left hX.layout,Set.image_insert_eq]
    rintro (hbad|hbad)
    · exact hs ⟨i,hbad.symm⟩
    exact h.not_seen hm.2.1 (by rw [seen_eq]; exact Set.image_mono (rest_sub _ _ _) hbad)
  have hc' := (h.transfer hu.after hi hlast).blocked
  unfold face at hc'
  rw [turn_row hli.symm, turn_other hjm.symm hkm.symm, turn_rest_other hjk hjm,
    turn_rest hX.layout] at hc'
  exact hm.2.1 (M.closure_mono (rest_sub _ _ _) hc')

lemma no_many_joint (hX : Optimum M c p X Q X) (hkm : k ≠ m)
    (hmany : 8*d < (joint M p Q X j k m).ncard) : False := by
  let D := joint M p Q X j k m
  have hle : d ≤ D.ncard := by change 8*d < D.ncard at hmany; omega
  have hk : M.IsBase (col X k) := by
    by_contra hb
    have hsub : D ⊆ {i | ¬ active M X k i} :=
      fun _ hi ↦ (h.transfer hX hi.1 hi.2.2.1).essential
    exact (h.inactive hX.layout hX.clean hb).not_ge (hle.trans (Set.ncard_le_ncard hsub))
  have hm : M.IsBase (col X m) := by
    by_contra hb
    have hsub : D ⊆ {i | ¬ active M X m i} :=
      fun _ hi ↦ (h.transfer hX hi.2.1 hi.2.2.2.1).essential
    exact (h.inactive hX.layout hX.clean hb).not_ge (hle.trans (Set.ncard_le_ncard hsub))
  let F (i : ι) := if i ∈ D then {i} ∪ {l | ¬ active M (turn X i j k) k l} ∪
    {l | X i k ∈ face M X m l} ∪ {l | X i m ∈ face M X k l} else ∅
  have hf (i : ι) : (F i).ncard ≤ 4*d := by
    by_cases hi : i ∈ D
    · rw [show F i = _ from if_pos hi]
      have ht := h.transfer hX hi.1 hi.2.2.1
      have hu := union_bound (union_bound (union_bound (Set.ncard_singleton i).le
        (h.inactive ht.after.layout ht.after.clean ht.defect).le)
        (h.omissions hX.clean hm hi.2.2.2.2.1)) (h.omissions hX.clean hk hi.2.2.2.2.2)
      exact hu.trans (by have := h.pos; omega)
    simp [F,hi]
  obtain ⟨⟨i,l⟩,hi,hl,h₁,h₂⟩ := (Set.ncard_pos (Set.toFinite (Pairs.free D F))).mp (by
    have he := Pairs.square_bound D F hf
    have hg : 2*(4*d) < D.ncard := by change 8*d < D.ncard at hmany; omega
    have hlt := Nat.mul_lt_mul_of_pos_right hg (h.pos.trans_le hle)
    rw [sq] at he
    omega)
  change l ∉ F i at h₁
  change i ∉ F l at h₂
  simp only [F,if_pos hi,if_pos hl,Set.mem_union,Set.mem_setOf_eq,Set.mem_singleton_iff,
    not_or,not_not] at h₁ h₂
  exact h.triangle hX hkm hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.2.2 hl.2.2.2.2.1
    h₁.1.1.1 hl.1.2.2.2 hl.2.1.2.2.2 h₁.1.1.2 h₂.2 h₁.1.2 h₂.1.2

lemma many_joint (hX : Layout c X) (hc : Clean p X) (hf : fixes B P X)
    (hs : S.ncard ≤ b/100) (hd : ¬ M.IsBase (col X j))
    (hl : thin Δ (M.closure (col X j))) :
    ∃ k m, k ≠ m ∧ 8*d < (joint M p (lock P j S) X j k m).ncard := by
  let H := M.closure (col X j)
  let R := ready M X A C H j
  obtain ⟨k,hk,he⟩ := h.ample hX hf hc hs hd hl
  let D := {i ∈ R | donor p X S H j i k}
  have hj := h.interior hf hd
  obtain ⟨m,hm,hmany⟩ := h.choose_column hX hf hs hj hk
    (show D ⊆ ready M X A C H j from fun _ hi ↦ hi.1)
  let E := {i ∈ D | donor p X S H j i m ∧ donor p X S H k i m}
  have hsize : 8*d < E.ncard := by
    change A.ncard ≤ 9*D.ncard at he
    change D.ncard ≤ 3*E.ncard at hmany
    have := h.many
    have := h.pos
    omega
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite E)).mp (by omega)
  refine ⟨k,m,hi.2.2.distinct.symm,hsize.trans_le (Set.ncard_le_ncard ?_)⟩
  intro r hr
  obtain ⟨⟨ha,hk'⟩,hm',hu⟩ := hr
  have ho {u : ι} (huC : u ∈ C) (hdu : donor p X S H j r u) :
      r ∈ outside M (lock P j S) X j u := by
    refine ⟨ha.2.1,hdu.2.1,?_,?_⟩
    · exact fun hp ↦ hp.elim ((h.free _ _).mpr ⟨ha.1,hj⟩) (fun h ↦ h.2 rfl)
    exact fun hp ↦ hp.elim ((h.free _ _).mpr ⟨ha.1,huC⟩) (fun h ↦ hdu.1 h.1)
  exact ⟨ho hk hk',ho hm hm',hk'.2.2.1,hm'.2.2.1,hu.2.2⟩

lemma repair (hX : Layout c X) (hc : Clean p X) (hf : fixes B P X)
    (hs : S.ncard ≤ b/100) (hd : ¬ M.IsBase (col X j))
    (hl : thin Δ (M.closure (col X j))) :
    ∃ Y, Safe c P S {j} X Y ∧ Clean p Y ∧ Pivot.score M X < Pivot.score M Y := by
  let Q := lock P j S
  obtain ⟨k,m,hne,hmany⟩ := h.many_joint hX hc hf hs hd hl
  by_contra hno
  have hx : Optimum M c p X Q X := by
    refine ⟨hX,hc,fun _ _ _ ↦ rfl,?_⟩
    intro Y hy hc' hf
    by_contra! hinc
    exact hno ⟨Y,⟨hy,fun i l hp ↦ hf _ _ (Or.inl hp),
      fun l hl hlj i ↦ hf i l (Or.inr ⟨hl,hlj⟩)⟩,hc',hinc⟩
  exact h.no_many_joint hx hne hmany

end Room
end Rota.Girth.Rect
