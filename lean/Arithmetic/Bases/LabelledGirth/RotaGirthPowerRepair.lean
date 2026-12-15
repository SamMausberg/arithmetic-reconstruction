import Arithmetic.Bases.LabelledGirth.RotaGirthPowerMass

/-!
# Repairing a sparse defect with two helper columns

All but three columns are temporarily frozen in full. The common-row
triangle bound uses only the freeze bounds on its two helper columns.
-/

noncomputable section
namespace Rota.Girth.Pivot

open Set Matroid
open scoped Classical

variable {α ι : Type*} {A X Y : ι → ι → α} {P : ι → ι → Prop}

def agreeOff (X Y : ι → ι → α) (U : Set ι) : Prop :=
  ∀ k ∉ U, ∀ r, Y r k = X r k

lemma fixes_chain (hX : fixes A P X) (hY : fixes X P Y) : fixes A P Y :=
  fun i k hp ↦ (hY i k hp).trans (hX i k hp)

variable [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {n d : ℕ} {j k l m : ι}

lemma Setup.many_common (h : Large M P n d) (hX : Layout c X)
    (hj : ¬ M.IsBase (col X j))
    (hk : 4 * {i | X i k ∈ M.closure (col X j)}.ncard ≤ n)
    (hl : 4 * {i | X i l ∈ M.closure (col X j)}.ncard ≤ n)
    {Q : ι → ι → Prop} (hQj : {i | Q i j}.ncard ≤ d)
    (hQk : {i | Q i k}.ncard ≤ d) (hQl : {i | Q i l}.ncard ≤ d) :
    3 * d < (outside M Q X j k ∩ outside M Q X j l).ncard := by
  let W := {i | Q i j} ∪ {i | Q i k} ∪ {i | Q i l} ∪ {i | ¬ active M X j i}
  let B := {i | X i k ∈ M.closure (col X j)} ∪ {i | X i l ∈ M.closure (col X j)}
  let S := outside M Q X j k ∩ outside M Q X j l
  have hw : W.ncard ≤ d + d + d + d :=
    union_bound (union_bound (union_bound hQj hQk) hQl) (h.inactive hX hj).le
  have hb : 4 * B.ncard ≤ n + n := by
    apply le_trans (Nat.mul_le_mul_left 4 (Set.ncard_union_le _ _))
    rw [Nat.mul_add]
    exact Nat.add_le_add hk hl
  have hc : Fintype.card ι ≤ (W ∪ B).ncard + S.ncard := by
    refine cover _ _ ?_
    intro i
    by_cases hi : i ∈ W ∪ B
    · exact Or.inl hi
    simp only [W, B, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hi
    obtain ⟨⟨⟨⟨hj', hk'⟩, hl'⟩, ha⟩, hxk, hxl⟩ := hi
    exact Or.inr ⟨⟨ha, hxk, hj', hk'⟩, ha, hxl, hj', hl'⟩
  rw [h.rows] at hc
  have hb' := Set.ncard_union_le W B
  have := h.size.nbig
  have := h.size.dpos
  change 3 * d < S.ncard
  omega

/-- Improve a layout with a sparse defect at `j`, keeping any two
specified columns `k` and `m` intact. The set U includes the defect
and at most two helper columns. -/
lemma Setup.repair (h : Large M P n d) (hX : Layout c X) (hj : ¬ M.IsBase (col X j))
    (hs : Sparse n (M.closure (col X j))) (hkj : k ≠ j) (hmj : m ≠ j) :
    ∃ (Y : ι → ι → α) (U : Set ι), Layout c Y ∧ fixes X P Y ∧ score M X < score M Y ∧
      U.ncard ≤ 3 ∧ j ∈ U ∧ k ∉ U ∧ m ∉ U ∧ agreeOff X Y U := by
  let E : Set ι := insert k (insert m {j})
  have he : E.ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (by simp)) _)
  obtain ⟨u, hue, hu⟩ := h.light_column hX hs (he.trans (by decide))
  obtain ⟨v, hve, hv⟩ := h.light_column hX hs
    ((Set.ncard_insert_le u E).trans (Nat.add_le_add_right he _))
  let U : Set ι := insert j (insert u {v})
  have hjU : j ∈ U := Or.inl rfl
  have huU : u ∈ U := Or.inr (Or.inl rfl)
  have hvU : v ∈ U := Or.inr (Or.inr rfl)
  simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hue hve
  have hku : k ∉ U := by simp [U, hkj, (Ne.symm hue.1), (Ne.symm hve.2.1)]
  have hmu : m ∉ U := by simp [U, hmj, (Ne.symm hue.2.1), (Ne.symm hve.2.2.1)]
  have hsize : U.ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (by simp)) _)
  let Q := fun i l ↦ P i l ∨ l ∉ U
  have hQ : ∀ l ∈ U, {i | Q i l}.ncard ≤ d := by
    intro l hl
    simpa [Q, hl] using h.freeze l
  by_contra hn
  have hx : Best M c X Q X := by
    refine ⟨hX, fun _ _ _ ↦ rfl, ?_⟩
    intro Y hy hf
    by_contra! hinc
    exact hn ⟨Y, U, hy, fun i l hp ↦ hf _ _ (Or.inl hp), hinc, hsize, hjU, hku, hmu,
      fun l hl i ↦ hf i l (Or.inr hl)⟩
  have hhigh := h.many_common hX hj hu hv (hQ j hjU) (hQ u huU) (hQ v hvU)
  exact hhigh.not_ge (h.common_on hx j (Ne.symm hve.1) (hQ u huU) (hQ v hvU))

end Rota.Girth.Pivot
