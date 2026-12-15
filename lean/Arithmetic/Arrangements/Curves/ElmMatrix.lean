import Arithmetic.Arrangements.Curves.ElmEight
import Arithmetic.Arrangements.Orbits.OrbitTheorem

/-! Moving between coordinate matrices and intrinsic triples. -/
noncomputable section
namespace Elm
open Orbit Module LinearMap

variable {K I J U W : Type} [Field K] [Fintype I] [Fintype J] [Fintype U] [Fintype W]
    [DecidableEq I] [DecidableEq J] [DecidableEq U]
    (M : Fin 3 → Matrix J I K) (X : Fin 3 → Matrix W U K)

theorem linear_hom (p : Matrix U I K × Matrix W J K) :
    p ∈ RankHom.Hom M X ↔ (Matrix.toLin' p.1,Matrix.toLin' p.2) ∈
      Hom (matrixRep M) (matrixRep X).arrow := by
  rw [RankHom.mem_hom]
  constructor
  · intro h i a
    have he := congrArg (fun m => Matrix.toLin' m a) (h i)
    simpa only [Matrix.toLin'_mul_apply] using he
  · intro h i
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
    exact LinearMap.ext (h i)

theorem h_matrix : finrank K (RankHom.Hom M X) = h (matrixRep M) (matrixRep X) := by
  let e : (Matrix U I K × Matrix W J K) ≃ₗ[K]
      ((matrixRep M).S →ₗ[K] (matrixRep X).S) × ((matrixRep M).T →ₗ[K] (matrixRep X).T) :=
    Matrix.toLin'.prodCongr Matrix.toLin'
  apply LinearEquiv.finrank_eq (e.ofSubmodules _ _ ?_)
  apply SetLike.ext
  intro y
  obtain ⟨p,rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv,e.symm_apply_apply]
  exact linear_hom M X p

theorem put (V : Rep K) {m n : ℕ} (hs : finrank K V.S = m) (ht : finrank K V.T = n) :
    ∃ X : Fin 3 → Matrix (Fin n) (Fin m) K, V.Iso (matrixRep X) := by
  subst m n
  let s := (finBasis K V.S).equivFun
  let t := (finBasis K V.T).equivFun
  let X := fun i => LinearMap.toMatrix' (via (V.arrow i) s t)
  refine ⟨X,s,t,fun i a => ?_⟩
  change _ = Matrix.toLin' (LinearMap.toMatrix' _) (s a)
  rw [Matrix.toLin'_toMatrix',via_apply,s.symm_apply_apply]
  rfl

variable [Cubic K] {t : Dot K}
theorem entrywise (he : Endless t) (Q : Fin 3 → Matrix J I K)
    (ha : (Shorter.A t).Iso (matrixRep M)) (hb : (Shorter.B K).Iso (matrixRep Q)) :
    RankHom.Order M Q ∧ RankHom.Pencils M Q ∧ ¬ Geometric M Q := by
  have h₀ : RankHom.Order M Q := by
    intro r s X
    rw [h_matrix,h_matrix,←h_iso _ ha,←h_iso _ hb]
    exact Shorter.order he (matrixRep X)
  refine ⟨h₀,(RankHom.order_iff M Q).mp h₀,?_⟩
  intro g
  obtain ⟨n,hn,h⟩ := geometric_pre g
  rw [←cl_eq.mpr ha,←cl_eq.mpr hb] at h
  exact Shorter.no_virtual he hn h

theorem matrices (he : Endless t) :
    ∃ P Q : Fin 3 → Matrix (Fin 14) (Fin 8) K,
    RankHom.Order P Q ∧ RankHom.Pencils P Q ∧ ¬ Geometric P Q := by
  obtain ⟨ha,hb,hc,hd⟩ := Shorter.shape t
  obtain ⟨P,hp⟩ := put _ ha hb
  obtain ⟨Q,hq⟩ := put _ hc hd
  exact ⟨P,Q,entrywise P he Q hp hq⟩

end Elm
