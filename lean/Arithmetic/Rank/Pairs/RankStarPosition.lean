import Arithmetic.Rank.Pairs.RankStarKernel
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Pairwise complementary frames, and their dual frames. -/
noncomputable section
namespace RankStar
open Matrix RankLoop
open scoped Matrix
variable {D K : Type} [Field K] [Fintype D] [DecidableEq D]

def Position (X : Pair D K) : Prop :=
  IsUnit (X 0) ∧ IsUnit (X 1) ∧ IsUnit (X 0 - 1) ∧
    IsUnit (X 1 - 1) ∧ IsUnit (X 1 - X 0)

theorem swap_cols (A B : Matrix (D ⊕ D) D K) :
    IsUnit (fromCols A B) ↔ IsUnit (fromCols B A) := by
  have he : fromCols A B = (fromCols B A).submatrix (Equiv.refl _) (Equiv.sumComm D D) := by
    ext i (j|j) <;> rfl
  rw [he,isUnit_submatrix_equiv]

theorem enough (A : Arrangement D K) :
    Complementary A ↔ ∀ i j, i < j → IsUnit (fromCols (A i) (A j)) := by
  refine ⟨fun h i j hij => h i j hij.ne,?_⟩
  intro h i j hij
  rcases hij.lt_or_gt with hlt|hgt
  · exact h i j hlt
  · rw [swap_cols]
    exact h j i hgt

theorem slopes (L R : Matrix D D K) :
    IsUnit (fromBlocks (1 : Matrix D D K) (1 : Matrix D D K) L R) ↔ IsUnit (R-L) := by
  rw [isUnit_iff_isUnit_det,det_fromBlocks_one₁₁,Matrix.mul_one,
    ←isUnit_iff_isUnit_det]

theorem vertical (L : Matrix D D K) :
    IsUnit (fromBlocks (1 : Matrix D D K) (0 : Matrix D D K) L (1 : Matrix D D K)) := by
  rw [isUnit_iff_isUnit_det,det_fromBlocks_one₁₁]
  simp

theorem vertical' (L : Matrix D D K) :
    IsUnit (fromBlocks (0 : Matrix D D K) (1 : Matrix D D K) (1 : Matrix D D K) L) := by
  rw [←fromCols_fromRows_eq_fromBlocks,swap_cols,fromCols_fromRows_eq_fromBlocks]
  exact vertical _

def family (L P Q : Matrix D D K) : Arrangement D K :=
  ![fromRows 1 0, fromRows 0 1, fromRows 1 L, fromRows 1 P, fromRows 1 Q]

theorem family_iff (L P Q : Matrix D D K) :
    Complementary (family L P Q) ↔ IsUnit L ∧ IsUnit P ∧ IsUnit Q ∧
      IsUnit (P-L) ∧ IsUnit (Q-L) ∧ IsUnit (Q-P) := by
  rw [enough]
  constructor
  · intro h
    have h₁ := h 0 2 (by decide)
    have h₂ := h 0 3 (by decide)
    have h₃ := h 0 4 (by decide)
    have h₄ := h 2 3 (by decide)
    have h₅ := h 2 4 (by decide)
    have h₆ := h 3 4 (by decide)
    simp [family,slopes] at h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals simp [family,slopes,h₁,h₂,h₃,h₄,h₅,h₆,vertical']

theorem frame_iff (X : Pair D K) : Complementary (frame X) ↔ Position X := by
  change Complementary (family 1 (X 0) (X 1)) ↔ _
  simp [family_iff,Position]

theorem probes_iff (X : Pair D K) : Complementary (probes X) ↔ Position X := by
  let B := family (-1) (-(X 0)ᵀ) (-(X 1)ᵀ)
  let e := Equiv.sumComm D D
  have he (i : Fin 5) : probes X i = (B i).submatrix e id := by
    fin_cases i <;> ext (j|j) k <;> rfl
  have hc : Complementary (probes X) ↔ Complementary B := by
    have aux (i j : Fin 5) :
        fromCols (probes X i) (probes X j) =
          (fromCols (B i) (B j)).submatrix e (Equiv.refl _) := by
      rw [he,he]; ext a (b|b) <;> rfl
    simp only [Complementary,aux,isUnit_submatrix_equiv]
  rw [hc]
  unfold B
  rw [family_iff]
  have h (M N : Matrix D D K) : IsUnit (-Mᵀ - -Nᵀ) ↔ IsUnit (M-N) := by
    rw [show -Mᵀ - -Nᵀ = -(M-N)ᵀ by rw [transpose_sub]; abel]
    rw [IsUnit.neg_iff,isUnit_transpose]
  have ht : (-1 : Matrix D D K) = -(1 : Matrix D D K)ᵀ := by simp
  rw [ht,h,h,h]
  simp [Position,isUnit_transpose]

end RankStar
