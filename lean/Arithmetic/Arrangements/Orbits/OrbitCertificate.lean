import Arithmetic.Arrangements.Orbits.OrbitTransport
import Arithmetic.Arrangements.Orbits.OrbitSplit

/-! Recover the concrete certificate used in the semidecision procedure. -/
noncomputable section
namespace Orbit
open Virtual LinearMap

variable {K : Type} [Field K]
  {I J U V P Q : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V] [DecidableEq P] [DecidableEq Q]

theorem Extn.matrices {D : Fin 3 → Matrix J I K} {A : Fin 3 → Matrix V U K}
    {B : Fin 3 → Matrix Q P K}
    (e : Extn (matrixRep D) (matrixRep A) (matrixRep B)) : Nonempty (Sequence D A B) := by
  obtain ⟨S,hs,hj⟩ := Short.matrices (I := I) (J := U) (L := P) (K := K) e.source
  obtain ⟨T,ht,hp⟩ := Short.matrices (I := J) (J := V) (L := Q) (K := K) e.target
  refine ⟨⟨S,T,fun i => ?_,fun i => ?_⟩⟩
  · rw [ht,hs]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    exact LinearMap.ext (e.left i)
  · rw [hp,hj]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    exact LinearMap.ext (e.right i)

theorem realize {s : RankHom.Code} {k : ℕ} (hk : 0 < k)
    (h : Pre (k • cl (matrixRep (coeff K s.1 s.2.1)))
             (k • cl (matrixRep (coeff K s.1 s.2.2)))) :
    Stable K s := by
  obtain ⟨D,M,B,z,⟨e⟩,hm,hb⟩ := h
  obtain ⟨Z,rfl⟩ := exists_rep z
  obtain ⟨u,v,W,hw⟩ := present D
  obtain ⟨p,q,Y,hy⟩ := present Z
  rw [hw,hy,←cl_copies,←cl_plus,←cl_plus] at hm
  rw [hy,←cl_copies,←cl_plus] at hb
  obtain ⟨f⟩ := e.transport (cl_eq.mp hw) (cl_eq.mp hm) (cl_eq.mp hb)
  exact ⟨k,u,v,p,q,hk,W,Y,f.matrices⟩

end Orbit
