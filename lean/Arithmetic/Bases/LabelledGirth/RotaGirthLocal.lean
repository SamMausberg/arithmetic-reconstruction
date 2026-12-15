import Arithmetic.Bases.LabelledGirth.RotaGirthLocalAverage

/-!
# A local obstruction to rearranging bases of high girth

Maximize total rank with specified cells frozen. Every deficient column
then spans a proper flat containing all but a small number of the labels
movable to that column. Only the column-wise bound on frozen cells is used.
-/

noncomputable section
namespace Rota.Girth

open Set Matroid
open scoped Classical

namespace Pivot

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {A X : ι → ι → α} {P : ι → ι → Prop} {n d a f : ℕ} {j : ι}

lemma Setup.movable_bound (h : Setup M P n d a f) (hA : Layout c A)
    (hX : Best M c A P X) (hj : ¬ M.IsBase (col X j)) :
    a * (movable A P j \ M.closure (col X j)).ncard ≤ (2 * a + 20) * d * n := by
  let U := fun k ↦ {i | ¬ active M X j i} ∪ outside M P X j k
  have hu : ∀ k, a * (U k).ncard ≤ (2 * a + 20) * d := by
    intro k
    have hb := Nat.mul_le_mul_left a
      (union_bound (h.inactive hX.layout hj).le (le_refl (outside M P X j k).ncard))
    change a * (U k).ncard ≤ a * (d + (outside M P X j k).ncard) at hb
    rw [Nat.mul_add] at hb
    have ht := h.final_bound hX j k
    calc
      a * (U k).ncard ≤ a * d + (a + 20) * d := hb.trans (Nat.add_le_add_left ht _)
      _ = (2 * a + 20) * d := by ring
  let S : Set (ι × ι) := {u | u.2 ∈ U u.1}
  let z : ι × ι → α := fun u ↦ X u.2 u.1
  have hs : movable A P j \ M.closure (col X j) ⊆ z '' S := by
    rintro x ⟨hx, ho⟩
    obtain ⟨i,k,rfl,hij,hik⟩ := fixes_movable_subset hA hX.layout hX.fixed j hx
    refine ⟨(k,i), ?_, rfl⟩
    by_cases ha : active M X j i
    · exact Or.inr ⟨ha, ho, hij, hik⟩
    exact Or.inl ha
  have he : S.ncard = ∑ k, (U k).ncard := count_prod (fun k i ↦ i ∈ U k)
  calc
    _ ≤ a * S.ncard := Nat.mul_le_mul_left a
      ((Set.ncard_le_ncard hs).trans Set.ncard_image_le)
    _ = ∑ k, a * (U k).ncard := by rw [he, Finset.mul_sum]
    _ ≤ ∑ _k : ι, (2 * a + 20) * d := Finset.sum_le_sum fun k _ ↦ hu k
    _ = (2 * a + 20) * d * n := by simp [h.rows, Nat.mul_comm n]

end Pivot

open Pivot

theorem localAssertion (α ι : Type*) [Fintype α] [Fintype ι] : LocalAssertion α ι := by
  intro n d a M c A P hd ha hbig hi _ hE hr hg _ hA hp hns
  let f := 3 * n / a
  have h : Setup M P n d a f := by
    refine ⟨⟨hd, ha, hbig, ?_⟩, hi, hE, hr, hg, ?_⟩
    · rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    intro j
    exact (Nat.le_div_iff_mul_le (show 0 < a by omega)).mpr
      ((Nat.mul_comm _ _).trans_le (hp j))
  obtain ⟨X, hX⟩ := exists_best M P hA
  obtain ⟨j, hj⟩ : ∃ j, ¬ M.IsBase (col X j) := by
    by_contra! hb
    exact hns ⟨X, hX.layout, hb⟩
  refine ⟨j, M.closure (col X j), M.closure_closure _, ?_, ?_,
    h.movable_bound hA hX hj⟩
  · unfold rk
    rw [M.eRk_closure_eq]
    exact h.rank_lt hX.layout hj
  intro i hip
  rw [← hX.fixed i j hip]
  exact h.in_span X j i

end Rota.Girth
