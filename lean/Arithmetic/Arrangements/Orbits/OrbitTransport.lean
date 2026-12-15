import Arithmetic.Arrangements.Orbits.OrbitMatrix

/-! Realizing a relation on isomorphism classes with chosen representatives. -/
noncomputable section
namespace Orbit
variable {K : Type} [Field K]
section Linear
variable {U V W U' V' W' : Type}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']

def via (f : U →ₗ[K] V) (a : U ≃ₗ[K] U') (b : V ≃ₗ[K] V') :=
  b.toLinearMap ∘ₗ f ∘ₗ a.symm.toLinearMap

@[simp] theorem via_apply (f : U →ₗ[K] V) (a : U ≃ₗ[K] U') (b : V ≃ₗ[K] V') (x : U') :
    via f a b x = b (f (a.symm x)) := rfl

theorem Short.transport {s : U →ₗ[K] V} {j : V →ₗ[K] W} (h : Short s j)
    (a : U ≃ₗ[K] U') (b : V ≃ₗ[K] V') (c : W ≃ₗ[K] W') :
    Short (via s a b) (via j b c) where
  inj := b.injective.comp (h.inj.comp a.symm.injective)
  onto := c.surjective.comp (h.onto.comp b.symm.surjective)
  middle v := by
    rw [via_apply,map_eq_zero_iff _ c.injective,h.middle]
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨a u,by rw [via_apply,a.symm_apply_apply,hu,b.apply_symm_apply]⟩
    · rintro ⟨u,rfl⟩
      exact ⟨a.symm u,by rw [via_apply,b.symm_apply_apply]⟩

end Linear
theorem isoArrow {A B : Rep K} {s : A.S ≃ₗ[K] B.S} {t : A.T ≃ₗ[K] B.T}
    (h : ∀ i x, t (A.arrow i x) = B.arrow i (s x)) (i) (x) :
    t.symm (B.arrow i x) = A.arrow i (s.symm x) := by
  apply t.injective
  rw [t.apply_symm_apply,h,s.apply_symm_apply]

theorem Extn.transport {A M B A' M' B' : Rep K} (e : Extn A M B)
    (ha : A.Iso A') (hm : M.Iso M') (hb : B.Iso B') : Nonempty (Extn A' M' B') := by
  obtain ⟨a,b,ea⟩ := ha
  obtain ⟨c,d,em⟩ := hm
  obtain ⟨f,g,eb⟩ := hb
  refine ⟨⟨_,_,_,_,e.source.transport a c f,e.target.transport b d g,?_,?_⟩⟩
  · intro i x
    rw [via_apply,via_apply,isoArrow (A:=A) (B:=A') ea,e.left,em]
  · intro i x
    rw [via_apply,via_apply,isoArrow (A:=M) (B:=M') em,e.right,eb]

open Module
theorem present (X : Rep K) :
    ∃ (a b : ℕ) (M : Fin 3 → Matrix (Fin b) (Fin a) K), cl X = cl (matrixRep M) := by
  let s := (finBasis K X.S).equivFun
  let t := (finBasis K X.T).equivFun
  let M := fun i => LinearMap.toMatrix' (via (X.arrow i) s t)
  refine ⟨_,_,M,cl_eq.mpr ⟨s,t,fun i x => ?_⟩⟩
  change _ = Matrix.toLin' (LinearMap.toMatrix' _) (s x)
  rw [Matrix.toLin'_toMatrix',via_apply,s.symm_apply_apply]
  rfl

end Orbit
