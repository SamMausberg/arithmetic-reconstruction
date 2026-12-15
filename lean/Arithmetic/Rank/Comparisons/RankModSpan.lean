import Arithmetic.Rank.Comparisons.RankModIntertwine

/-!
For an arbitrary probe, span the leading images of all morphisms from
the first module. This is invariant and satisfies the two constraints
needed to extend any morphism from the second module.
-/
namespace RankMod
open RankLoop LinearMap Module
open scoped Matrix
variable {K : Type*} [Field K] {D Y : Type} [Fintype D] [Fintype Y]
  [DecidableEq D] [DecidableEq Y]
  (M : Pair D K) (X : Pair Y K)

noncomputable def span : Submodule K (Y → K) :=
  ⨆ F : Hom (encode M) X, range (first F.val).mulVecLin

omit [DecidableEq Y] in
theorem first_range (F : Hom (encode M) X) : range (first F.val).mulVecLin ≤ span M X :=
  le_iSup (fun G : Hom (encode M) X => range (first G.val).mulVecLin) F

omit [DecidableEq Y] in
theorem span_agree {A B : Matrix Y Y K}
    (h : ∀ F : Hom (encode M) X, A * first F.val = B * first F.val) :
    ∀ y ∈ span M X, A *ᵥ y = B *ᵥ y := by
  have hs : span M X ≤ ker (A.mulVecLin - B.mulVecLin) := by
    apply iSup_le
    intro F y hF
    obtain ⟨z,rfl⟩ := hF
    rw [mem_ker,sub_apply,sub_eq_zero]
    change A *ᵥ first F.val *ᵥ z = B *ᵥ first F.val *ᵥ z
    rw [Matrix.mulVec_mulVec,h,Matrix.mulVec_mulVec]
  exact fun _ hy => sub_eq_zero.mp (mem_ker.mp (hs hy))

theorem span_invariant (i : Fin 2) :
    ∀ y ∈ span M X, unpack X i *ᵥ y ∈ span M X := by
  have hs : span M X ≤ (span M X).comap (unpack X i).mulVecLin := by
    apply iSup_le
    intro F y hF
    obtain ⟨z,rfl⟩ := hF
    change unpack X i *ᵥ first F.val *ᵥ z ∈ span M X
    rw [Matrix.mulVec_mulVec,←(first_mem M X F).2.2 i,←Matrix.mulVec_mulVec]
    exact first_range M X F ⟨_,rfl⟩
  exact fun _ hy => hs hy

theorem coordinates (S : Submodule K (Y → K)) :
    ∃ n, ∃ J : Matrix Y (Fin n) K, ∃ C : Matrix (Fin n) Y K,
    C * J = 1 ∧ (∀ x, J *ᵥ x ∈ S) ∧ (∀ y ∈ S, (J*C) *ᵥ y = y) := by
  let n := finrank K S
  let e : (Fin n → K) ≃ₗ[K] S := LinearEquiv.ofFinrankEq _ _ (by simp [n])
  obtain ⟨f,hf⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let J := S.subtype.comp e.toLinearMap
  let C := e.symm.toLinearMap.comp f
  have he (x : S) : f x = x := congrArg (fun g : S →ₗ[K] S => g x) hf
  refine ⟨n,J.toMatrix',C.toMatrix',?_,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    change e.symm (f (e x)) = x
    rw [he,e.symm_apply_apply]
  · intro x
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
    exact (e x).property
  · intro y hy
    rw [← Matrix.toLin'_apply,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    change S.subtype (e (e.symm (f y))) = y
    rw [e.apply_symm_apply]
    exact congrArg S.subtype (he ⟨y,hy⟩)

end RankMod
