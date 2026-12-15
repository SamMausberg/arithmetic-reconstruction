import Arithmetic.Bases.RepeatedPoints.RotaFullRectData

/-! Double counting over arbitrary sets of active rows and columns. -/
noncomputable section
namespace Rota.Girth.Rect
open Set Matroid Pivot Route
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V B : ι → ι → α} {P Q : ι → ι → Prop} {n d b : ℕ}
    {i j k l m a r s t : ι} {S T E A C : Set ι} {H Δ : Set α} {x y z : α}
    {o : Option ι}

variable [Fintype α] [Fintype ι]

omit [Fintype α] in
lemma count_in (S : Set ι) (R : ι → Prop) [DecidablePred R] :
    {i ∈ S | R i}.ncard = ∑ i ∈ S.toFinset, if R i then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card', ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  apply congrArg Finset.card
  ext i
  simp

lemma count_swap (S : Set ι) (D : Set α) (R : ι → α → Prop) :
    (∑ i ∈ S.toFinset, {x ∈ D | R i x}.ncard) =
    ∑ x ∈ D.toFinset, {i ∈ S | R i x}.ncard := by
  simp_rw [count_in]
  exact Finset.sum_comm

omit [Fintype α] in
lemma average (D C : Set ι) (R : ι → ι → Prop) (hp : 0 < C.ncard)
    (hr : ∀ i ∈ D, C.ncard ≤ 3*{l ∈ C | R i l}.ncard) :
    ∃ l ∈ C, D.ncard ≤ 3*{i ∈ D | R i l}.ncard := by
  by_contra! hn
  have hne : C.toFinset.Nonempty := by
    obtain ⟨l,hl⟩ := (Set.ncard_pos (Set.toFinite _)).mp hp
    exact ⟨l,Set.mem_toFinset.mpr hl⟩
  have hsum := Finset.sum_le_sum (s := D.toFinset) (fun i hi ↦ hr i (Set.mem_toFinset.mp hi))
  rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card',← Finset.mul_sum,
    count_swap D C R,Finset.mul_sum] at hsum
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun l hl ↦ hn l (Set.mem_toFinset.mp hl)
  rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card',Nat.mul_comm] at hlt
  exact hlt.not_ge hsum

lemma incidence (D : Set α) (R : ι → α → Prop) (T : Set ι)
    (hp : 0 < D.ncard)
    (hc : ∀ x ∈ D, {i ∈ T | R i x}.ncard ≤ d)
    (hr : ∀ i ∈ T, D.ncard ≤ 5*{x ∈ D | R i x}.ncard) :
    T.ncard ≤ 5*d := by
  have hsum := Finset.sum_le_sum (s := T.toFinset) (fun i hi ↦ hr i (Set.mem_toFinset.mp hi))
  rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card',← Finset.mul_sum,
    count_swap T D R] at hsum
  have hs := Finset.sum_le_sum (s := D.toFinset) (fun x hx ↦ hc x (Set.mem_toFinset.mp hx))
  rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card',Nat.mul_comm] at hs
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [Nat.mul_assoc]
  exact hsum.trans (Nat.mul_le_mul_left 5 hs)

namespace Room

variable (h : Room M c p P B Δ A C n d b)
include h

omit [Fintype α] in
lemma rows_sum (hX : Layout c X) (hf : fixes B P X) (H : Set α) :
    (∑ i ∈ A.toFinset, {l ∈ C | X i l ∈ H}.ncard) = (Δ ∩ H).ncard := by
  rw [← Route.sum_rows hX (Δ ∩ H)]
  trans ∑ i ∈ A.toFinset, {l | X i l ∈ Δ ∩ H}.ncard
  · exact Finset.sum_congr rfl (fun i hi ↦ by simp [h.live hX hf,Set.mem_toFinset.mp hi])
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by
    simp [h.live hX hf,show i ∉ A from fun e ↦ hi (Set.mem_toFinset.mpr e)])

omit [Fintype α] in
lemma overlaps (hX : Layout c X) (hf : fixes B P X) (hj : j ∈ C) :
    100*(Δ ∩ p ⁻¹' seen p X j).ncard ≤ Δ.ncard := by
  rw [← h.rows_sum hX hf, h.mass, Finset.mul_sum]
  have hu : (∑ _i ∈ A.toFinset, b) = A.ncard*b := by
    rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card']
  rw [← hu]
  exact Finset.sum_le_sum fun i hi ↦
    (Nat.mul_le_mul_left 100 (h.hit hX hf i (Set.mem_toFinset.mp hi) j hj)).trans
      (Nat.mul_div_le b 100)

lemma nonflex_count (hX : Layout c X) (hf : fixes B P X) (hc : Clean p X) (hj : j ∈ C) :
    {i | ¬ flexible M X Δ j i}.ncard ≤ 5*d := by
  by_cases hb : M.IsBase (col X j)
  · let R (i : ι) (x : α) := x ∈ face M X j i ∧ p x ∉ seen p X j
    let T := {i | ¬ flexible M X Δ j i}
    refine incidence Δ R T h.live_pos ?_ ?_
    · intro x _
      by_cases hx : p x ∈ seen p X j
      · simp [R,hx]
      exact (Set.ncard_le_ncard fun _ hi ↦ hi.2.1).trans (h.omissions hc hb hx)
    intro i hi
    have h₁ : Δ.ncard ≤ 4*(Δ ∩ face M X j i).ncard :=
      le_of_not_gt fun hh ↦ hi (Or.inr hh)
    have h₂ : Δ ∩ face M X j i ⊆ {x ∈ Δ | R i x} ∪ (Δ ∩ p ⁻¹' seen p X j) := by
      intro x hx
      by_cases hx' : p x ∈ seen p X j
      · exact Or.inr ⟨hx.1,hx'⟩
      exact Or.inl ⟨hx.1,hx.2,hx'⟩
    have h₃ := (Set.ncard_le_ncard h₂).trans (Set.ncard_union_le _ _)
    have := h.overlaps hX hf hj
    omega
  have hsub : {i | ¬ flexible M X Δ j i} ⊆ {i | ¬ active M X j i} :=
    fun _ hi ha ↦ hi (Or.inl ha)
  exact ((Set.ncard_le_ncard hsub).trans (h.inactive hX hc hb).le).trans (by omega)

end Room
end Rota.Girth.Rect
