import Arithmetic.Arrangements.Orbits.OrbitRecover
import Arithmetic.Rank.Comparisons.RankModSigned

/-! Removing the common inactive part of the recovered tuple. -/
noncomputable section
namespace Orbit
open RankLoop Virtual
variable {K : Type} [Field K] {I J U V : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

def relabel (K : Type) [Field K] (e : I ≃ U) : (I → K) ≃ₗ[K] (U → K) where
  toFun x := x ∘ e.symm
  invFun x := x ∘ e
  left_inv x := by funext; simp
  right_inv x := by funext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq J] [DecidableEq V] in
theorem cl_reindex (A : Fin 3 → Matrix J I K) (s : I ≃ U) (t : J ≃ V) :
    cl (matrixRep A) = cl (matrixRep (fun i => Matrix.reindex t s (A i))) := by
  apply cl_eq.mpr
  refine ⟨relabel K s,relabel K t,fun i x => ?_⟩
  funext y
  exact (s.symm.sum_comp (fun j => A i (t.symm y) j * x j)).symm

omit [DecidableEq J] in
theorem cl_column (A : Fin 3 → Matrix J I K) (S T : Matrix I I K)
    (hs : S*T = 1) (ht : T*S = 1) :
    cl (matrixRep (fun i => A i * S)) = cl (matrixRep A) := by
  let f : (I → K) ≃ₗ[K] (I → K) := {
    toFun := Matrix.toLin' S
    invFun := Matrix.toLin' T
    left_inv := fun x => by
      change T.mulVec (S.mulVec x) = x
      rw [Matrix.mulVec_mulVec,ht,Matrix.one_mulVec]
    right_inv := fun x => by
      change S.mulVec (T.mulVec x) = x
      rw [Matrix.mulVec_mulVec,hs,Matrix.one_mulVec]
    map_add' := map_add _
    map_smul' := map_smul _ }
  exact cl_eq.mpr ⟨f,LinearEquiv.refl _ _,fun i x =>
    (Matrix.mulVec_mulVec x (A i) S).symm⟩

theorem inactive (K I J : Type) [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] :
    ∃ z : Cls K, ∀ A : Fin 3 → Matrix J I K,
      cl (matrixRep (RankLoop.pull (embed A))) = cl (matrixRep A) + z := by
  obtain ⟨n,k,s,t,h⟩ := pull_corner K I J
  let Z : Fin 3 → Matrix (Fin k) (Fin n) K := fun _ => 0
  refine ⟨cl (matrixRep Z),fun A => ?_⟩
  rw [cl_reindex (RankLoop.pull (embed A)) s t,← cl_plus]
  exact congrArg (fun U => cl (matrixRep U)) (funext (h A))

theorem inactive_group (K I J : Type) [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] :
    ∃ z : Cls K, ∀ A : Fin 3 → Matrix J I K,
      cl (matrixRep (RankMod.pull (RankMod.encode (embed A)))) = cl (matrixRep A) + z := by
  obtain ⟨z,hz⟩ := inactive K I J
  let Z : Fin 3 → Matrix (Slots I J ⊕ Slots I J) (Slots I J ⊕ Slots I J) K := fun _ => 0
  refine ⟨z + cl (matrixRep Z),fun A => ?_⟩
  obtain ⟨S,T,hs,ht,he⟩ := RankMod.pull_encode _ (RankMod.unit_embed A)
  rw [←add_assoc,←hz,←cl_plus,← cl_column (RankMod.pull (RankMod.encode (embed A))) S T hs ht]
  exact congrArg (fun U => cl (matrixRep U)) (funext he)

end Orbit
