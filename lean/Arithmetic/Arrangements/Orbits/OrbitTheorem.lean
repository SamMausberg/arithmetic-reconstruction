import Arithmetic.Arrangements.Orbits.OrbitZariski
import Arithmetic.Arrangements.Orbits.OrbitCertificate
import Arithmetic.Arrangements.ExactSequences.VirtualTheorem
import Arithmetic.Rank.Comparisons.RankHomOrder

/-! Geometric separation after arbitrary amplification and stabilization. -/
noncomputable section
namespace Orbit
open Virtual RankHom
variable {K : Type} [Field K] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

def Geometric (A B : Fin 3 → Matrix J I K) : Prop :=
  ∃ (k : ℕ), 0 < k ∧ ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V)
    (_ : DecidableEq U) (_ : DecidableEq V) (Z : Fin 3 → Matrix V U K),
    Closure (plus (copies (Fin k) A) Z) (plus (copies (Fin k) B) Z)

theorem geometric_pre {A B : Fin 3 → Matrix J I K} (g : Geometric A B) :
    ∃ n : ℕ, 0 < n ∧ Pre (n • cl (matrixRep A)) (n • cl (matrixRep B)) := by
  obtain ⟨k,hk,U,V,_,_,_,_,Z,h⟩ := g
  obtain ⟨r,hr,hp⟩ := closure_pre h
  rw [cl_plus,cl_plus,cl_copies,cl_copies,smul_add,smul_add,smul_smul,smul_smul] at hp
  exact ⟨r*k,Nat.mul_pos hr hk,hp.cancel⟩

theorem geometric_stable {s : Code}
    (g : Geometric (coeff K s.1 s.2.1) (coeff K s.1 s.2.2)) : Stable K s := by
  obtain ⟨r,hr,h⟩ := geometric_pre g
  exact realize hr h

theorem separation :
    ∃ (n : ℕ) (M N : Support), ∀ (K : Type) [Field K],
      let A := RankHom.cast K (decode n M)
      let B := RankHom.cast K (decode n N)
      Order A B ∧ Pencils A B ∧ ¬Stable K (n,M,N) ∧ ¬Geometric A B := by
  obtain ⟨n,M,N,h⟩ := binary_counterexample.{0}
  refine ⟨n,M,N,fun K _ => ?_⟩
  obtain ⟨ho,hv⟩ := h K
  exact ⟨ho,(order_iff _ _).mp ho,hv,fun g => hv (geometric_stable
    (by rw [coeff_cast,coeff_cast]; exact g))⟩

end Orbit
