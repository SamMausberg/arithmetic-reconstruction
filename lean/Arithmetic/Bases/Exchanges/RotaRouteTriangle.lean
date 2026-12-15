import Arithmetic.Bases.Exchanges.RotaRouteTransfer

/-! # The three-column obstruction with low projected overlaps -/

noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H W : Set α} {x y z : α}

variable [Fintype α] [Fintype ι] {A : ι → ι → α}

def joint (M : Matroid α) (p : α → β) (Q : ι → ι → Prop)
    (X : ι → ι → α) (j k m : ι) : Set ι :=
  {i | i ∈ outside M Q X j k ∧ i ∈ outside M Q X j m ∧
    p (X i j) ∉ seen p X k ∧ p (X i j) ∉ seen p X m ∧
    p (X i k) ∉ seen p X m ∧ p (X i m) ∉ seen p X k}

def block (M : Matroid α) (p : α → β) (Q : ι → ι → Prop) (X : ι → ι → α) (k m i : ι) : Set ι :=
  {l | l ∉ hits p X k m ∧ l ∉ hits p X m k ∧ ¬ Q l k ∧ ¬ Q l m ∧
    (X l m ∈ face M X k i ∨ X l k ∈ face M X m i)}

namespace Data

variable (h : Data M c p P n d μ W)
include h

lemma triangle (hX : Optimum M c p A Q X) (hkm : k ≠ m)
    (hk : i ∈ outside M Q X j k) (hm : i ∈ outside M Q X j m)
    (hc : p (X i j) ∉ seen p X k) (he : p (X l k) ∉ seen p X m)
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
    · exact hkm (h.row_inj hX.layout i hbad.symm)
    exact h.not_seen hm.2.1 (by rw [seen_eq]; exact Set.image_mono (rest_sub _ _ _) hbad)
  have hc' := (h.transfer hu.after hi hlast).blocked
  unfold face at hc'
  rw [turn_row hli.symm, turn_other hjm.symm hkm.symm, turn_rest_other hjk hjm,
    turn_rest hX.layout] at hc'
  exact hm.2.1 (M.closure_mono (rest_sub _ _ _) hc')

lemma triangle_row (hX : Optimum M c p A Q X) (hkm : k ≠ m)
    (hwc : Guard M P W X) (hq : ∀ i j, P i j → Q i j)
    (hQk : {r | Q r k}.ncard ≤ 2*d) (hQm : {r | Q r m}.ncard ≤ 2*d) (hb : M.IsBase (col X m))
    (hi : i ∈ joint M p Q X j k m) :
    Fintype.card ι ≤ (7*d + ((joint M p Q X j k m)ᶜ).ncard) +
      (block M p Q X k m i).ncard := by
  obtain ⟨hk,hm,hck,_,hdm,_⟩ := hi
  let U := {i} ∪ {l | Q l k} ∪ {l | Q l m} ∪
    {l | ¬ active M (turn X i j k) k l} ∪ {l | X i k ∈ face M X m l}
  have hU : U.ncard ≤ 7*d := by
    have ht := h.transfer hX hk hck
    have hfix : fixes X P (turn X i j k) :=
      turn_fixes (fun _ _ _ ↦ rfl) (fun hp ↦ hk.2.2.1 (hq _ _ hp))
        (fun hp ↦ hk.2.2.2 (hq _ _ hp))
    have hg := hwc.update hX.layout ht.after.layout hfix
    have he : U.ncard ≤ 1 + 2*d + 2*d + d + d :=
      union_bound (union_bound (union_bound (union_bound
        (Set.ncard_singleton i).le hQk) hQm)
          (h.inactive ht.after.layout ht.after.clean hg ht.defect).le)
            (h.omissions hX.clean hb hdm (hwc.free (fun hp ↦ hk.2.2.2 (hq _ _ hp))))
    have := h.pos
    omega
  let D := joint M p Q X j k m
  have hW := union_bound hU (le_refl (Dᶜ).ncard)
  refine (cover (U ∪ Dᶜ) _ ?_).trans (Nat.add_le_add_right hW _)
  intro l
  by_cases hw : l ∈ U ∪ Dᶜ
  · exact Or.inl hw
  simp only [U,Set.mem_union,Set.mem_setOf_eq,Set.mem_singleton_iff,
    Set.mem_compl_iff,not_or,not_not] at hw
  obtain ⟨⟨⟨⟨⟨hne,hq⟩,hr⟩,ha⟩,h₂⟩,_,_,_,_,hek,hem⟩ := hw
  refine Or.inr ⟨hem,hek,hq,hr,?_⟩
  by_contra! hn
  exact h.triangle hX hkm hk hm hck hek hne hq hr ha hn.1 h₂ hn.2

lemma no_many_joint (hX : Optimum M c p A Q X) (hkm : k ≠ m)
    (hwc : Guard M P W X) (hq : ∀ i j, P i j → Q i j)
    (hQk : {r | Q r k}.ncard ≤ 2*d) (hQm : {r | Q r m}.ncard ≤ 2*d)
    (hmany : n ≤ 20*(joint M p Q X j k m).ncard) : False := by
  let U := joint M p Q X j k m
  have hle : d ≤ U.ncard := by
    change n ≤ 20*U.ncard at hmany
    have := h.huge
    omega
  have hk : M.IsBase (col X k) := by
    by_contra hb
    have hsub : U ⊆ {i | ¬ active M X k i} :=
      fun _ hi ↦ (h.transfer hX hi.1 hi.2.2.1).essential
    exact (h.inactive hX.layout hX.clean hwc hb).not_ge (hle.trans (Set.ncard_le_ncard hsub))
  have hm : M.IsBase (col X m) := by
    by_contra hb
    have hsub : U ⊆ {i | ¬ active M X m i} :=
      fun _ hi ↦ (h.transfer hX hi.2.1 hi.2.2.2.1).essential
    exact (h.inactive hX.layout hX.clean hwc hb).not_ge (hle.trans (Set.ncard_le_ncard hsub))
  have hcol (l : ι) : {i | l ∈ block M p Q X k m i}.ncard ≤ 2*d := by
    by_cases h₁ : l ∈ hits p X k m
    · simp [block,h₁]
    by_cases h₂ : l ∈ hits p X m k
    · simp [block,h₂]
    by_cases h₃ : Q l k
    · simp [block,h₃]
    by_cases h₄ : Q l m
    · simp [block,h₄]
    have hu := union_bound
      (h.omissions hX.clean hk h₁ (hwc.free (fun hp ↦ h₄ (hq _ _ hp))))
      (h.omissions hX.clean hm h₂ (hwc.free (fun hp ↦ h₃ (hq _ _ hp))))
    rw [two_mul]
    exact (Set.ncard_le_ncard (fun _ hi ↦ hi.2.2.2.2)).trans hu
  have hg := grid U (block M p Q X k m)
    (fun _ hi ↦ h.triangle_row hX hkm hwc hq hQk hQm hm hi) hcol
  rw [h.rows] at hg
  have hh := Set.ncard_add_ncard_compl U
  rw [Nat.card_eq_fintype_card,h.rows] at hh
  change U.ncard*n ≤ U.ncard*(7*d+(Uᶜ).ncard) + n*(2*d) at hg
  change n ≤ 20*U.ncard at hmany
  have hd : 47*d < U.ncard := by
    have := h.huge
    have := h.pos
    omega
  have hpos : 0 < U.ncard := h.pos.trans_le hle
  nlinarith only [hg,congrArg (U.ncard * ·) hh,
    Nat.mul_le_mul_right (2*d) hmany,Nat.mul_lt_mul_of_pos_left hd hpos]

end Data

end Rota.Girth.Route
