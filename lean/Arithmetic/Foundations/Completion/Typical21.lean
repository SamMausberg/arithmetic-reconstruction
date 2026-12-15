import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The real obstruction to completing the three blocks and singletons

Consider the images of the coordinate vectors in a quotient of the
space of rows. Each of four families U,V,W,Z has t members. The last
row equations are allowed to degenerate to projective dependences.
This file proves the real rank obstruction in that quotient. It does
not address transversality, perturbations, or the generic complex rank.
-/
namespace Typical21
open Module Submodule
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- This is the step which fails over the complex numbers. A nonzero
pair and its quarter-turn span the real plane. -/
theorem plane (A B C : Submodule ℝ E) (a v b w : E)
    (ha : a ∈ A) (hv : v ∈ A) (hb : b ∈ B) (hw : w ∈ B)
    (hc : a + b ∈ C) (hd : v + w ∈ C)
    (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0)
    (he : x • (a + w) + y • (v - b) = 0) :
    a ∈ C ⊔ (A ⊓ B) ∧ v ∈ C ⊔ (A ⊓ B) := by
  let S := C ⊔ (A ⊓ B)
  have hn : x^2 + y^2 ≠ 0 := by
    rcases hxy with h|h
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)).ne'
  have e : x • a + y • v = y • b - x • w := by
    calc
      _ = x • (a + w) + y • (v - b) + (y • b - x • w) := by module
      _ = _ := by rw [he, zero_add]
  have hf : x • a + y • v ∈ S := by
    apply mem_sup_right
    exact ⟨A.add_mem (A.smul_mem x ha) (A.smul_mem y hv),
      e.symm ▸ B.sub_mem (B.smul_mem y hb) (B.smul_mem x hw)⟩
  have hg : x • v - y • a ∈ S := by
    have t : x • v - y • a =
        (x • (v + w) - y • (a + b)) + (x • a + y • v) := by rw [e]; module
    rw [t]
    exact S.add_mem (mem_sup_left (C.sub_mem (C.smul_mem x hd) (C.smul_mem y hc))) hf
  constructor
  · apply (S.smul_mem_iff hn).mp
    rw [show (x^2 + y^2) • a = x • (x • a + y • v) - y • (x • v - y • a) by module]
    exact S.sub_mem (S.smul_mem x hf) (S.smul_mem y hg)
  · apply (S.smul_mem_iff hn).mp
    rw [show (x^2 + y^2) • v = y • (x • a + y • v) + x • (x • v - y • a) by module]
    exact S.add_mem (S.smul_mem y hf) (S.smul_mem x hg)

variable [FiniteDimensional ℝ E]

theorem dimension (A B C : Submodule ℝ E) (h₁ : A ⊔ B = ⊤)
    (h₂ : C ⊔ (A ⊓ B) = ⊤) :
    2 * finrank ℝ E ≤ finrank ℝ A + finrank ℝ B + finrank ℝ C := by
  have h := finrank_sup_add_finrank_inf_eq A B
  have k := finrank_sup_add_finrank_inf_eq C (A ⊓ B)
  rw [h₁, finrank_top] at h
  rw [h₂, finrank_top] at k
  omega

variable {ι : Type*} [Fintype ι]
def space (U : ι → E) := span ℝ (Set.range U)

omit [FiniteDimensional ℝ E] [Fintype ι] in
lemma here (U : ι → E) (i : ι) : U i ∈ space U := subset_span (Set.mem_range_self i)

omit [FiniteDimensional ℝ E] in
lemma size (U : ι → E) : finrank ℝ (space U) ≤ Fintype.card ι :=
  finrank_range_le_card U

/-- Closed incidence conditions for arbitrary possibly degenerate
quotients. None of U,V,W needs to generate the corresponding test
space. In particular a singleton may be a vertical line. -/
theorem closed_bound (U V W Z : ι → E)
    (A B C : Submodule ℝ E)
    (a : finrank ℝ A ≤ Fintype.card ι) (b : finrank ℝ B ≤ Fintype.card ι)
    (w : finrank ℝ C ≤ Fintype.card ι)
    (hu : ∀ i, U i ∈ A) (hv : ∀ i, V i ∈ B) (hw : ∀ i, W i ∈ C)
    (h₁ : ∀ i, W i - Z i ∈ A)
    (h₂ : ∀ i, Z i - U i ∈ B)
    (h₃ : ∀ i, U i + V i ∈ C)
    (h₄ : ∀ i, ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
      x • Z i + y • (W i + U i - V i) = 0)
    (gen : ∀ S : Submodule ℝ E, (∀ i, U i ∈ S) → (∀ i, V i ∈ S) →
      (∀ i, W i ∈ S) → (∀ i, Z i ∈ S) → S = ⊤) :
    2 * finrank ℝ E ≤ 3 * Fintype.card ι := by
  have p (i : ι) : W i - Z i + U i ∈ A := A.add_mem (h₁ i) (hu i)
  have h : A ⊔ B = ⊤ := by
    have z (i : ι) : Z i ∈ A ⊔ B := by
      rw [← sub_add_cancel (Z i) (U i)]
      exact (A ⊔ B).add_mem (mem_sup_right (h₂ i)) (mem_sup_left (hu i))
    refine gen _ (fun i => mem_sup_left (hu i)) (fun i => mem_sup_right (hv i)) ?_ z
    intro i
    rw [← sub_add_cancel (W i) (Z i)]
    exact (A ⊔ B).add_mem (mem_sup_left (h₁ i)) (z i)
  let S := C ⊔ (A ⊓ B)
  have pair (i : ι) : U i ∈ S ∧ W i - Z i + U i ∈ S := by
    obtain ⟨x, y, ne, rel⟩ := h₄ i
    refine (plane A B C (U i) (W i - Z i + U i) (V i) (Z i - U i)
      (hu i) (p i) (hv i) (h₂ i) (h₃ i) ?_ (x+y) y ?_ ?_)
    · rw [show W i - Z i + U i + (Z i - U i) = W i by module]
      exact hw i
    · by_cases hy : y = 0
      · exact Or.inl (by rw [hy, add_zero]; exact ne.resolve_right (not_not.mpr hy))
      · exact Or.inr hy
    · rw [show U i + (Z i - U i) = Z i by module,
          show W i - Z i + U i - V i = (W i + U i - V i) - Z i by module]
      rw [add_smul, smul_sub]
      exact (show _ = x • Z i + y • (W i + U i - V i) by module).trans rel
  have u (i : ι) : U i ∈ S := (pair i).1
  have c : S = ⊤ := by
    have w (i : ι) : W i ∈ S := mem_sup_left (hw i)
    refine gen S u ?_ w ?_
    · intro i
      rw [← add_sub_cancel_left (U i) (V i)]
      exact S.sub_mem (mem_sup_left (h₃ i)) (u i)
    · intro i
      rw [← sub_sub_cancel (W i) (Z i)]
      exact S.sub_mem (w i) ((S.add_mem_iff_left (u i)).mp (pair i).2)
  have d := dimension A B C h c
  omega

/-- Blocks (∗,0,I,−I), (−I,∗,0,I), (I,I,∗,0) followed by the
projective singleton tests (I,−I,I,D). For a finite choice D take
x=Dᵢᵢ and y=1. The first three hypotheses hold since the completed
rows vanish in the quotient. -/
theorem corank_bound (U V W Z : ι → E)
    (h₁ : ∀ i, W i - Z i ∈ space U)
    (h₂ : ∀ i, Z i - U i ∈ space V)
    (h₃ : ∀ i, U i + V i ∈ space W)
    (h₄ : ∀ i, ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
      x • Z i + y • (W i + U i - V i) = 0)
    (gen : ∀ S : Submodule ℝ E, (∀ i, U i ∈ S) → (∀ i, V i ∈ S) →
      (∀ i, W i ∈ S) → (∀ i, Z i ∈ S) → S = ⊤) :
    2 * finrank ℝ E ≤ 3 * Fintype.card ι := by
  exact closed_bound U V W Z (space U) (space V) (space W) (size U) (size V) (size W)
    (here U) (here V) (here W) h₁ h₂ h₃ h₄ gen

end Typical21
