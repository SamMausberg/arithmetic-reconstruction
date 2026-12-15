import Arithmetic.Foundations.Completion.Schur16
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The diagonal in factor analysis

We verify the PSD Schur criterion, the two by two block and the arithmetic
used in the graph construction. The routing of tests, degree count, and
the complexity and approximation statements are proved in the article.
-/

namespace Graphs21
open Matrix
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
  {B : Matrix I I ℝ} {W : Matrix I J ℝ} {D : Matrix J J ℝ}

/-- In a PSD completion, every pivot null vector is invisible to the tests. -/
theorem kernel_hidden (h : (fromBlocks B W Wᴴ D).PosSemidef)
    (x : I → ℝ) (hx : B *ᵥ x = 0) : Wᴴ *ᵥ x = 0 := by
  let v : I ⊕ J → ℝ := Sum.elim x 0
  have mv : fromBlocks B W Wᴴ D *ᵥ v = Sum.elim (0 : I → ℝ) (Wᴴ *ᵥ x) := by
    rw [fromBlocks_mulVec]
    have h₁ : v ∘ Sum.inl = x := rfl
    have h₂ : v ∘ Sum.inr = 0 := rfl
    rw [h₁, h₂, hx, mulVec_zero, mulVec_zero, add_zero, add_zero]
  have hv : star v ⬝ᵥ fromBlocks B W Wᴴ D *ᵥ v = 0 := by
    rw [mv, dotProduct, Fintype.sum_sum_type]
    simp [v]
  have e := (h.dotProduct_mulVec_zero_iff v).mp hv
  rw [mv] at e
  exact funext fun j => congrFun e (.inr j)

/-- Visibility need hold only on vectors in the kernel of B. -/
theorem pivot_positive (h : (fromBlocks B W Wᴴ D).PosSemidef)
    (seen : ∀ x, B *ᵥ x = 0 → Wᴴ *ᵥ x = 0 → x = 0) : B.PosDef := by
  have hb : B.PosSemidef := h.submatrix Sum.inl
  refine ⟨hb.1, fun x hx => lt_of_le_of_ne (hb.2 x) ?_⟩
  intro e
  have h₁ := (hb.dotProduct_mulVec_zero_iff x).mp e.symm
  exact hx (seen x h₁ (kernel_hidden h x h₁))

variable [DecidableEq I]

/-- Exactly one trailing block works at the pivot rank. -/
theorem at_budget (hp : B.PosDef) :
    (fromBlocks B W Wᴴ D).PosSemidef ∧
    (fromBlocks B W Wᴴ D).rank ≤ Fintype.card I ↔ D = Wᴴ * B⁻¹ * W := by
  letI := hp.isUnit.invertible
  have r (Y : Matrix J J ℝ) :=
    Schur16.rank_schur B B⁻¹ W Wᴴ Y (mul_inv_of_invertible _) (inv_mul_of_invertible _)
  have r₀ : (fromBlocks B W Wᴴ (Wᴴ * B⁻¹ * W)).rank = Fintype.card I := by
    rw [r, sub_self, Matrix.rank_zero, add_zero]
  constructor
  · rintro ⟨_, hd⟩
    apply Schur16.corner_unique B W Wᴴ
    · rw [Matrix.rank_of_isUnit _ hp.isUnit]
      have := r D
      omega
    · rw [Matrix.rank_of_isUnit _ hp.isUnit, r₀]
  · rintro rfl
    refine ⟨?_, r₀.le⟩
    rw [PosDef.fromBlocks₁₁ _ _ hp, sub_self]
    exact PosSemidef.zero

/-- The inverse block has entries a, -b, 1/2. Its inverse must have
off-diagonal one. -/
theorem gate (a b : ℝ) (hb : 0 < b) :
    (!![1 / (2*b), 1; 1, a / b] : Matrix (Fin 2) (Fin 2) ℝ) *
        !![a, -b; -b, 1/2] = 1 ↔ a = 2 * (b + b^2) := by
  have h : b ≠ 0 := hb.ne'
  constructor
  · intro e
    have t := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) e
    simp [Matrix.mul_apply, Fin.sum_univ_two] at t
    field_simp at t
    linarith
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

def gateValue (b : ℝ) : ℝ := 2 * (b + b^2)

theorem multiplication (x y z : ℝ) :
    gateValue (x/16) + gateValue (y/16) + z/64 =
      gateValue (x/16 + y/16) ↔ x*y = z := by
  unfold gateValue
  constructor <;> intro e <;> linarith

theorem signed_product (u v w : ℝ) :
    4*(u*v) + 3/2 = 2*u + 2*v + w ↔ (4*u-2)*(4*v-2) = 4*w-2 := by
  constructor <;> intro e <;> linarith

theorem cap (u h v η : ℝ) (test : u + η = h + v) :
    η ≤ v ↔ h ≤ u := by
  constructor <;> intro e <;> linarith

/-- The open semicircle in the article is an exact rational parametrization. -/
theorem decode (p q : ℝ) (hq : 0 < q)
    (circle : (p - 1/2)^2 + q^2 = q/2) :
    let x := (p - 1/2)/q
    p = 1/2 + x/(2*(1+x^2)) ∧ q = 1/(2*(1+x^2)) := by
  let x := (p - 1/2)/q
  have t : q * x = p - 1/2 := by
    unfold x
    field_simp
  have s : q * (2*(1+x^2)) = 1 := by
    apply mul_left_cancel₀ hq.ne'
    rw [mul_one]
    rw [← t] at circle
    linarith
  change p = 1/2 + x/(2*(1+x^2)) ∧ q = 1/(2*(1+x^2))
  have ht : 2 * (1+x^2) ≠ 0 := by positivity
  refine ⟨?_, (eq_div_iff ht).mpr s⟩
  rw [← sub_eq_iff_eq_add', eq_div_iff ht, ← t, mul_comm q x, mul_assoc, s, mul_one]

end
end Graphs21
