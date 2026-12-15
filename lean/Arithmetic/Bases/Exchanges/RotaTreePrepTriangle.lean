import Arithmetic.Bases.Exchanges.RotaTreePrepared

/-!
# Three exchanges outside the prescribed part

The current layout maximizes the score with some extra cells fixed.
A move gaining rank in one column must cost a rank in its donor.
Three columns would violate optimality if they admitted too many common
exchanges. The incidence count here omits every prescribed label.
-/

noncomputable section
namespace Rota.Girth.Pivot
open Set Matroid

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {A X Y : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ} {i j k l m : ι}

lemma Prepared.transfer (h : Prepared M Y P n d) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (hi : i ∈ outside M Q X j k) : Transfer M c A Q X i j k := by
  let Y := turn X i j k
  have hy : Layout c Y := turn_layout hX.layout _ _ _
  have hf : fixes A Q Y := turn_fixes hX.fixed hi.2.2.1 hi.2.2.2
  have hmax := hX.max Y hy hf
  have hs := score_turn M X i (h.outside_ne hi)
  have hj : rk M (col Y j) = rk M (col X j) + 1 := by
    have hr : rk M (col X j) = rk M (rest X j i) :=
      (congrArg (rk M) (col_eq_insert X j i)).trans (rank_mem hi.1)
    have ho : X i k ∉ face M X j i := (active_closure hi.1) ▸ hi.2.1
    rw [hr, turn_col_left hX.layout]
    exact rank_out (h.every _) ho
  have ht : rk M (col Y k) + 1 ≤ rk M (col X k) := by
    change score M Y + _ + _ = _ + rk M (col Y j) + rk M (col Y k) at hs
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
  have he : score M X = score M Y := by
    change score M Y + _ + _ = _ + rk M (col Y j) + rk M (col Y k) at hs
    omega
  exact ⟨hX, ⟨hy, hf, fun Z hz hfix ↦ (hX.max Z hz hfix).trans_eq he⟩, hn, hb⟩

lemma Prepared.triangle (h : Prepared M Y P n d) {Q : ι → ι → Prop} (hX : Best M c A Q X) (hkm : k ≠ m)
    (hk : i ∈ outside M Q X j k) (hm : i ∈ outside M Q X j m)
    (hli : l ≠ i) (hfk : ¬ Q l k) (hfm : ¬ Q l m)
    (ha : active M (turn X i j k) k l)
    (h₁ : X l m ∉ face M X k i) (h₂ : X i k ∉ face M X m l)
    (h₃ : X l k ∉ face M X m i) : False := by
  have hjk := h.outside_ne hk
  have hjm := h.outside_ne hm
  have ht := h.transfer hX hk
  have hl : l ∈ outside M Q (turn X i j k) k m := by
    refine ⟨ha, ?_, hfk, hfm⟩
    rw [ht.span, turn_row hli]
    exact h₁
  have hu := h.transfer ht.after hl
  have hi : i ∈ outside M Q (turn (turn X i j k) l k m) m j := by
    refine ⟨hu.cross hli.symm ?_, ?_, hm.2.2.2, hk.2.2.1⟩
    · unfold face
      rw [turn_row hli, turn_rest hX.layout]
      exact h₃
    · rw [hu.span, turn_row hli.symm, turn_left, face,
        turn_rest_other hjm.symm hkm.symm]
      exact h₂
  have hc := (h.transfer hu.after hi).blocked
  unfold face at hc
  rw [turn_row hli.symm, turn_other hjm.symm hkm.symm, turn_rest_other hjk hjm,
    turn_rest hX.layout] at hc
  exact hm.2.1 (M.closure_mono (rest_sub _ _ _) hc)

lemma Prepared.base_of_many (h : Prepared M X P n d) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (hq : d ≤ (outside M Q X j k).ncard) : M.IsBase (col X k) := by
  by_contra hb
  have hsub : outside M Q X j k ⊆ {i | ¬ active M X k i} :=
    fun _ hi ↦ (h.transfer hX hi).essential
  exact (h.inactive hX.layout hb).not_ge (hq.trans (Set.ncard_le_ncard hsub))

lemma Prepared.triangle_row (h : Prepared M X P n d) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (hkm : k ≠ m) (hle : ∀ a b, P a b → Q a b)
    (hQk : {r | Q r k}.ncard ≤ 2*d) (hQm : {r | Q r m}.ncard ≤ 2*d) (hb : M.IsBase (col X m))
    (hk : i ∈ outside M Q X j k) (hm : i ∈ outside M Q X j m) :
    Fintype.card ι ≤ 4 * d + 3 * (2*d) +
      {l | ¬ Q l k ∧ ¬ Q l m ∧ (X l m ∈ face M X k i ∨ X l k ∈ face M X m i)}.ncard := by
  let U := {i} ∪ {l | Q l k} ∪ {l | Q l m} ∪
    {l | ¬ active M (turn X i j k) k l} ∪ {l | X i k ∈ face M X m l}
  have hU : U.ncard ≤ 4 * d + 3 * (2*d) := by
    have ht := h.transfer hX hk
    have ht' : Prepared M (turn X i j k) P n d := h.update
      (turn_fixes (fun _ _ _ ↦ rfl) (fun hp ↦ hk.2.2.1 (hle _ _ hp))
        (fun hp ↦ hk.2.2.2 (hle _ _ hp)))
    have he : U.ncard ≤ 1 + 2*d + 2*d + d + d :=
      union_bound (union_bound (union_bound (union_bound
        (Set.ncard_singleton i).le hQk) hQm)
          (ht'.inactive ht.after.layout ht.defect).le)
            (h.omissions hb (layout_notMem hX.layout hkm i)
              (fun hp ↦ hk.2.2.2 (hle _ _ ((prescribed_iff hX.layout).mp hp))))
    have := h.size.dpos
    omega
  refine (cover U _ ?_).trans (Nat.add_le_add_right hU _)
  intro l
  by_contra hn
  have h₀ : l ≠ i := fun he ↦ hn (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl he)))))
  have h₁ : ¬ Q l k := fun he ↦ hn (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr he)))))
  have h₂ : ¬ Q l m := fun he ↦ hn (Or.inl (Or.inl (Or.inl (Or.inr he))))
  have h₃ : active M (turn X i j k) k l := by
    by_contra he
    exact hn (Or.inl (Or.inl (Or.inr he)))
  exact h.triangle hX hkm hk hm h₀ h₁ h₂ h₃
    (fun he ↦ hn (Or.inr ⟨h₁,h₂,Or.inl he⟩)) (fun he ↦ hn (Or.inl (Or.inr he)))
    (fun he ↦ hn (Or.inr ⟨h₁,h₂,Or.inr he⟩))

lemma Prepared.common_on (h : Prepared M X P n d) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (j : ι) (hkm : k ≠ m) (hle : ∀ a b, P a b → Q a b)
    (hQk : {r | Q r k}.ncard ≤ 2*d) (hQm : {r | Q r m}.ncard ≤ 2*d) :
    (outside M Q X j k ∩ outside M Q X j m).ncard ≤ 3 * d := by
  let S := outside M Q X j k ∩ outside M Q X j m
  by_cases hS : S.ncard < d
  · change S.ncard ≤ 3 * d
    omega
  have hk := h.base_of_many hX ((le_of_not_gt hS).trans
    (Set.ncard_le_ncard (show S ⊆ outside M Q X j k from Set.inter_subset_left)))
  have hm := h.base_of_many hX ((le_of_not_gt hS).trans
    (Set.ncard_le_ncard (show S ⊆ outside M Q X j m from Set.inter_subset_right)))
  let R := fun i ↦ {l | ¬ Q l k ∧ ¬ Q l m ∧
    (X l m ∈ face M X k i ∨ X l k ∈ face M X m i)}
  have hcol : ∀ l, {i | l ∈ R i}.ncard ≤ 2 * d := by
    intro l
    by_cases h₁ : Q l k
    · simp [R,h₁]
    by_cases h₂ : Q l m
    · simp [R,h₂]
    have ho := union_bound
      (h.omissions hk (layout_notMem hX.layout hkm.symm l)
        (fun hp ↦ h₂ (hle _ _ ((prescribed_iff hX.layout).mp hp))))
      (h.omissions hm (layout_notMem hX.layout hkm l)
        (fun hp ↦ h₁ (hle _ _ ((prescribed_iff hX.layout).mp hp))))
    rw [two_mul]
    exact (Set.ncard_le_ncard (fun _ hi ↦ hi.2.2)).trans ho
  have hg := grid S R (fun _ hi ↦ h.triangle_row hX hkm hle hQk hQm hm hi.1 hi.2) hcol
  rw [h.rows] at hg
  exact h.size.coarse hg

end Rota.Girth.Pivot
