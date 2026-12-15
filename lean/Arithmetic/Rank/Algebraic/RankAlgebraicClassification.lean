import Arithmetic.Rank.Algebraic.RankAlgebraicJoint
import Mathlib.Algebra.Field.ULift

/-!
Every nonnegative real algebraic number occurs as a normalized rank
infimum. Diagonal matrices suffice, over all fields simultaneously.
-/
universe u
namespace RankAlgebraic
open NCPoly
noncomputable section

variable {I T : Type*} [Fintype T] {K : Type*} [Field K]

def replicate (f : T → Expr I) (m : ℕ) (j : Fin m × T) := f j.2

theorem scaled_rank (f : T → Expr I) (m : ℕ) {n : ℕ}
    (X : I → Matrix (Fin n) (Fin n) K) :
    NCPoly.rank (diagonal (replicate f m)) X = m * NCPoly.rank (diagonal f) X := by
  simp [diagonal_cost,defect,replicate,Fintype.sum_prod_type]

theorem scaled_glb {f : T → Expr I} {a : ℝ} {m : ℕ} (hm : 0 < m)
    (h : IsGLB (NCPoly.costs K (diagonal f)) a) :
    IsGLB (NCPoly.costs K (diagonal (replicate f m))) (m*a) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  constructor
  · rintro _ ⟨n,hn,X,rfl⟩
    rw [scaled_rank,Nat.cast_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.1 ⟨n,hn,X,rfl⟩) hm'.le
  · intro v hv
    rw [mul_comm,←div_le_iff₀ hm']
    apply h.2
    rintro _ ⟨n,hn,X,rfl⟩
    have he : v ≤ (NCPoly.rank (diagonal (replicate f m)) X:ℝ) / n := hv ⟨n,hn,X,rfl⟩
    rw [scaled_rank,Nat.cast_mul,mul_div_assoc] at he
    rw [div_le_iff₀ hm',mul_comm]
    exact he

theorem nonneg {f : T → Expr I} {a : ℝ} (h : IsGLB (NCPoly.costs K (diagonal f)) a) :
    0 ≤ a := by
  apply h.2
  rintro _ ⟨n,hn,X,rfl⟩
  positivity

theorem zero (K : Type*) [Field K] :
    IsGLB (NCPoly.costs K (diagonal (fun _ : Unit => (0:Expr Unit)))) 0 := by
  apply IsLeast.isGLB
  refine ⟨⟨1,Nat.one_pos,fun _ => 0,?_⟩,?_⟩
  · simp [diagonal_cost,defect,rankAt]
  · rintro _ ⟨n,hn,X,rfl⟩
    positivity

theorem classification {x : ℝ} (ha : IsAlgebraic ℤ x) :
    (∃ (I T : Type) (_ : Fintype I) (_ : Fintype T) (f : T → Expr I),
      ∀ (K : Type u) [Field K], IsGLB (NCPoly.costs K (diagonal f)) x) ↔ 0 ≤ x := by
  constructor
  · rintro ⟨I,T,hI,hT,f,h⟩
    exact nonneg (h (ULift.{u} ℚ))
  · intro hx
    rcases eq_or_lt_of_le hx with hx|hx
    · subst x
      exact ⟨Unit,Unit,inferInstance,inferInstance,fun _ => 0,zero⟩
    obtain ⟨m,hm⟩ := exists_nat_gt x
    have hm' : 0 < (m:ℝ) := hx.trans hm
    have hm₀ : 0 < m := by exact_mod_cast hm'
    have ha' : IsAlgebraic ℤ (x/m) := by
      rw [div_eq_mul_inv]
      exact ha.mul (isAlgebraic_nat _).inv
    obtain ⟨I,T,hI,hT,f,hf⟩ := realize ha' (div_pos hx hm') ((div_lt_one hm').mpr hm)
    refine ⟨I,Fin m × T,hI,inferInstance,replicate f m,fun K _ => ?_⟩
    simpa only [mul_div_cancel₀ _ hm'.ne'] using scaled_glb hm₀ (hf K)

end
end RankAlgebraic
