import Arithmetic.Rank.Algebraic.RankAlgebraicModel
import Arithmetic.Rank.Algebraic.RankAlgebraicExpressions
import Arithmetic.Rank.Algebraic.RankAlgebraicCharge

/-!
A finite polynomial system with simultaneous rank control for every
subset of the recurrence types. The exact witnesses use only partial
permutations of the standard basis and all outputs are coordinate
projections in a common labeling of that basis.
-/
namespace RankAlgebraic
open RankGap.Transfer Module LinearMap NCPoly
noncomputable section
open scoped Classical

variable {ι K W : Type*} [Fintype ι] [Field K] [AddCommGroup W] [Module K W]

def PartialMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :=
  Permutation (Pi.basisFun K (Fin n)) (Matrix.toLinAlgEquiv' M)

def Projects {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (θ : Fin n → ι) (H : Finset ι) :=
  ∀ j, M.mulVecLin ((Pi.basisFun K (Fin n)) j) =
    if θ j ∈ H then (Pi.basisFun K (Fin n)) j else 0

namespace Recurrence
variable {S : Recurrence ι} {k : ℕ} (b : Basis (S.Path k) K W)

theorem variable_action (r : S.Letter) : Permutation b (pack (Path.model b) r) := by
  cases r with
  | E i => exact ⟨_,Path.keep_partial _,rfl⟩
  | T i => exact ⟨_,Path.shift_partial _,rfl⟩
  | U a => exact ⟨_,Path.prepend_partial _ _,rfl⟩
  | J a => exact ⟨_,Partial.reverse_partial _,rfl⟩
  | A a =>
    exact Permutation.mul ⟨_,Path.prepend_partial _ _,rfl⟩
      ⟨_,Partial.reverse_partial _,rfl⟩
  | B a =>
    exact Permutation.mul ⟨_,Path.shift_partial _,rfl⟩
      ⟨_,Partial.reverse_partial _,rfl⟩

theorem projection (H : Finset ι) (x : S.Path k) :
    eval (pack (Path.model b)) (S.output H) (b x) = if x.start ∈ H then b x else 0 := by
  rw [eval_output,unpack_pack,System.pick,LinearMap.sum_apply]
  simp

variable (S) (K : Type*) [Field K]

theorem witness_at {n : ℕ} (e : S.Path k ≃ Fin n) :
    ∃ X : S.Letter → Matrix (Fin n) (Fin n) K,
      defect S.rel X ≤ Fintype.card S.Test ∧ (∀ r, PartialMatrix (X r)) ∧
      ∃ θ : Fin n → ι, ∀ H, Projects (eval X (S.output H)) θ H := by
  let b := (Pi.basisFun K (Fin n)).reindex e.symm
  let Y := pack (Path.model b)
  let X := matrices Y
  have hY : actions X = Y := actions_matrices Y
  refine ⟨X,?_,?_,fun j => (e.symm j).start,?_⟩
  · have h : ∀ r, rk (eval Y (S.rel r)) ≤ 1 := (iff_good Y 1).mpr (Path.good b)
    simp only [defect,rankAt_eq,hY]
    exact (Finset.sum_le_sum (fun r _ => h r)).trans_eq (by simp)
  · intro r
    change Permutation (Pi.basisFun K (Fin n)) (actions X r)
    have he : b.reindex e = Pi.basisFun K (Fin n) := by ext i; simp [b]
    rw [hY,←he]
    exact (variable_action b r).reindex e
  · intro H j
    rw [eval_actions,hY]
    simpa [b,Y] using projection b H (e.symm j)

variable [Nonempty ι]

theorem witness (k : ℕ) :
    ∃ n > k, ∃ X : S.Letter → Matrix (Fin n) (Fin n) K,
      defect S.rel X ≤ Fintype.card S.Test ∧ (∀ r, PartialMatrix (X r)) ∧
      ∃ θ : Fin n → ι, ∀ H, Projects (eval X (S.output H)) θ H :=
  ⟨_,Path.large S k,S.witness_at K (Fintype.equivFin (S.Path k))⟩

theorem cheap : Cheap K S.rel (Fintype.card S.Test) := by
  intro k
  obtain ⟨n,hn,X,hd,_⟩ := S.witness K k
  exact ⟨n,hn,X,hd⟩

theorem stable (H : Finset ι) : Stable K S.rel S.penalty (S.output H) (S.weight H) := by
  intro n X
  have h : (unpack (actions X)).Good (defect S.rel X) := by
    rw [←iff_good]
    intro r
    rw [←rankAt_eq]
    exact Finset.single_le_sum (f := fun t => rankAt X (S.rel t))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  rw [rankAt_eq,eval_output]
  simpa only [finrank_pi,Fintype.card_fin] using h.bound H

theorem glb (H : Finset ι) :
    IsGLB (NCPoly.costs K (charge S.rel S.penalty (S.output H))) (S.weight H) :=
  infimum (S.stable K H) (S.cheap K)

end Recurrence
end
end RankAlgebraic
