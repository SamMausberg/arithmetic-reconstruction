import Arithmetic.Rank.Machines.RankUniversalCodes
import Arithmetic.Rank.Machines.RankUniversalScalars
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
A single simple finite extension supplies a tag for any prescribed
finite prefix. The use of the extension disappears upon restriction
of scalars, without changing the normalized rank.
-/
namespace RankUniversal
open IntermediateField
open scoped Polynomial
noncomputable section

variable {K : Type*} [Field K]

theorem tag_exists (K : Type*) [Field K] [Infinite K] (k : ℕ) :
    Nonempty (Tag K k) := by
  obtain ⟨z,hz⟩ : ∃ z : K, z^(k.factorial+1) ≠ z := by
    by_contra! h
    have he : (Polynomial.X : K[X])^(k.factorial+1) = Polynomial.X := by
      apply Polynomial.funext
      intro z
      simp [h]
    have hd := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_X] at hd
    have := Nat.factorial_pos k
    omega
  refine ⟨z,?_,?_⟩
  · rintro rfl
    exact hz (by simp)
  · intro j hj hjk he
    apply hz
    obtain ⟨d,hd⟩ := Nat.dvd_factorial hj hjk
    rw [pow_succ,hd,pow_mul,he,one_pow,one_mul]

theorem tags_in_extension (K : Type*) [Field K] (k : ℕ) :
    ∃ E : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K E ∧ Nonempty (Tag E k) := by
  obtain ⟨t⟩ := tag_exists (AlgebraicClosure K) k
  let E := K⟮t.z⟯
  let z : E := ⟨t.z,mem_adjoin_simple_self K t.z⟩
  have hv : E.val z = t.z := rfl
  refine ⟨E,IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral _),⟨z,?_,?_⟩⟩
  · intro he
    apply t.nz
    rw [← hv,he,map_zero]
  · intro j hj hjk he
    apply t.good j hj hjk
    rw [← hv,← map_pow,he,map_one]

theorem prefix_descent {ι σ τ : Type*} [Fintype τ] {F : Matrix σ τ (NCPoly.Expr ι)}
    {k : ℕ} {x : ℝ}
    (h : ∀ E : IntermediateField K (AlgebraicClosure K),
      Tag E k → x ∈ NCPoly.costs E F) : x ∈ NCPoly.costs K F := by
  obtain ⟨E,hE,t⟩ := tags_in_extension K k
  exact NCPoly.finite_extension_costs K E F (h E (Classical.choice t))

end
end RankUniversal
