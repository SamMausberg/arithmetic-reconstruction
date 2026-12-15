import Arithmetic.Rank.Profiles.FibonacciModel

/-!
Transfer the growing modules to square matrices over the original field.
No assumption on the characteristic or cardinality of that field is used.
-/

namespace FibonacciRank
open LinearMap Module
universe u

theorem growing_model (K : Type u) [Field K] (N : ℕ) :
    ∃ (X Y : Type u) (_ : AddCommGroup X) (_ : Module K X) (_ : AddCommGroup Y)
      (_ : Module K Y) (_ : FiniteDimensional K X) (_ : FiniteDimensional K Y),
      Nonempty (Model K X Y) ∧ N < finrank K (X × Y) := by
  induction N with
  | zero =>
    refine ⟨K, (Fin 0 → K), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, ⟨Model.seed K⟩, ?_⟩
    simp [finrank_prod]
  | succ N ih =>
    obtain ⟨X,Y,ax,mx,ay,my,fx,fy,⟨m⟩,h⟩ := ih
    refine ⟨(X × Y) × K,X,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,⟨m.grow⟩,?_⟩
    rw [finrank_prod,finrank_prod,finrank_self]
    omega

variable {K X Y W : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]

theorem matrices_from_maps [FiniteDimensional K W]
    (E T U V J K₀ A B C D : End K W) (z : W →ₗ[K] K) (p : W)
    (ee : E*E = E) (te : T*E = E*T) (eu : E*U = U) (fv : (1-E)*V = V)
    (uj : U*J-E = -(z.smulRight p)) (vk : V*K₀ = 1-E)
    (ua : U = A*T) (vc : V = C*(T*E)) (ub : B*U = T) (vd : D*V = T*E)
    (tu : T*U = U*T) (tv : T*V = V*T) :
    let n := finrank K W
    ∃ E T U V J K₀ A B C D : Matrix (Fin n) (Fin n) K,
      errors E T U V J K₀ A B C D ≤ 1 := by
  let basis := finBasis K W
  let e := LinearMap.toMatrixAlgEquiv basis
  have h : (e U * e J - e E).rank ≤ 1 := by
    rw [← map_mul, ← map_sub, uj, map_neg, neg]
    change (LinearMap.toMatrix basis basis (z.smulRight p)).rank ≤ 1
    rw [LinearMap.toMatrix_smulRight]
    exact Matrix.rank_vecMulVec_le _ _
  refine ⟨e E,e T,e U,e V,e J,e K₀,e A,e B,e C,e D,?_⟩
  have he := congrArg e ee
  have ht := congrArg e te
  have hu := congrArg e eu
  have hv := congrArg e fv
  have hk := congrArg e vk
  have ha := congrArg e ua
  have hc := congrArg e vc
  have hb := congrArg e ub
  have hd := congrArg e vd
  have htu := congrArg e tu
  have htv := congrArg e tv
  simp only [map_mul,map_sub,map_one] at he ht hu hv hk ha hc hb hd htu htv
  unfold errors base_error
  rw [he,hu,← ha,hb,hv,hk,← hc,hd,htu,htv,ht]
  simpa using h

set_option maxHeartbeats 800000 in
theorem matrices_from_model [FiniteDimensional K X] [FiniteDimensional K Y]
    (m : Model K X Y) :
    let n := finrank K (X × Y)
    ∃ E T U V J K₀ A B C D : Matrix (Fin n) (Fin n) K,
      errors E T U V J K₀ A B C D ≤ 1 := by
  let i := inl K X Y
  let j := inr K X Y
  let f := fst K X Y
  let g := snd K X Y
  let E : End K (X × Y) := i.comp f
  let T : End K (X × Y) := m.tx.prodMap m.ty
  let U : End K (X × Y) := i.comp m.u
  let V : End K (X × Y) := j.comp (m.v.comp f)
  let J : End K (X × Y) := m.s.comp f
  let K₀ : End K (X × Y) := i.comp (m.t.comp g)
  let A : End K (X × Y) := i.comp m.a
  let B : End K (X × Y) := m.b.comp f
  let C : End K (X × Y) := j.comp (m.c.comp f)
  let D : End K (X × Y) := i.comp (m.d.comp g)
  have Fx (w : X × Y) : (1-E) w = (0,w.2) := by
    obtain ⟨x,y⟩ := w
    simp [E,i,f]
  apply matrices_from_maps E T U V J K₀ A B C D (m.z.comp f) (m.p,0)
  · apply LinearMap.ext
    intro w
    rfl
  · apply LinearMap.ext
    intro w
    change (m.tx w.1,m.ty 0) = (m.tx w.1,0)
    rw [map_zero]
  · apply LinearMap.ext
    intro w
    rfl
  · apply LinearMap.ext
    intro w
    rw [End.mul_apply,Fx]
    rfl
  · apply LinearMap.ext
    intro w
    change (m.u (m.s w.1), (0:Y)) - (w.1,0) = -(m.z w.1 • (m.p,(0:Y)))
    rw [m.us]
    simp [Prod.smul_mk]
  · apply LinearMap.ext
    intro w
    rw [Fx]
    change ((0:X),m.v (m.t w.2)) = (0,w.2)
    rw [m.vs]
  · apply LinearMap.ext
    intro w
    change (m.u w,(0:Y)) = (m.a ((m.tx.prodMap m.ty) w),0)
    rw [m.ua]
  · apply LinearMap.ext
    intro w
    change ((0:X),m.v w.1) = (0,m.c (m.tx w.1))
    rw [m.vc]
  · apply LinearMap.ext
    intro w
    exact m.ub w
  · apply LinearMap.ext
    intro w
    change (m.d (m.v w.1),(0:Y)) = (m.tx w.1,m.ty 0)
    rw [m.vd,map_zero]
  · apply LinearMap.ext
    intro w
    change (m.tx (m.u w),m.ty 0) = (m.u ((m.tx.prodMap m.ty) w),0)
    rw [m.ut,map_zero]
  · apply LinearMap.ext
    intro w
    change (m.tx 0,m.ty (m.v w.1)) = (0,m.v (m.tx w.1))
    rw [m.vt,map_zero]

/-- Arbitrarily large finite models with one or fewer rank errors. -/
theorem fibonacci_witness (K : Type u) [Field K] (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ E T U V J K₀ A B C D : Matrix (Fin n) (Fin n) K,
      errors E T U V J K₀ A B C D ≤ 1 := by
  obtain ⟨X,Y,ax,mx,ay,my,fx,fy,⟨m⟩,h⟩ := growing_model K N
  exact ⟨_,h,matrices_from_model m⟩

end FibonacciRank
