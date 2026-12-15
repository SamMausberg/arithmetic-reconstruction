import Arithmetic.Rank.Comparisons.RankLoopBasic

/-!
The definition of Hom order with coordinate probes also compares
arbitrary finite-dimensional probes.
-/
namespace RankLoop
noncomputable section
open Module
open scoped Matrix
variable {K : Type*} [Field K] {ι U V : Type} [Fintype U] [Fintype V]
  {W Y : Type*} [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]

def Test (A : ι → Matrix V U K) (X : ι → W →ₗ[K] Y) :
    Submodule K ((U → W) × (V → Y)) where
  carrier := {p | ∀ i u, (∑ v, A i v u • p.2 v) = X i (p.1 u)}
  zero_mem' := by intro i u; simp
  add_mem' := by intro p q hp hq i u; simp [smul_add,Finset.sum_add_distrib,hp i u,hq i u]
  smul_mem' := by
    intro r p hp i u
    simp only [Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,smul_comm (A i _ _),
      ←Finset.smul_sum,hp i u,map_smul]

omit [Fintype U] in
theorem mem_test {A : ι → Matrix V U K} {X : ι → W →ₗ[K] Y}
    {p : (U → W) × (V → Y)} :
    p ∈ Test A X ↔ ∀ i u, (∑ v, A i v u • p.2 v) = X i (p.1 u) := Iff.rfl

variable {r s : ℕ} (e : W ≃ₗ[K] (Fin r → K)) (f : Y ≃ₗ[K] (Fin s → K))
  (A : ι → Matrix V U K) (X : ι → W →ₗ[K] Y)

def tester (i : ι) : Matrix (Fin s) (Fin r) K :=
  (f.toLinearMap.comp ((X i).comp e.symm.toLinearMap)).toMatrix'

theorem tester_apply (i : ι) (w : W) : tester e f X i *ᵥ e w = f (X i w) := by
  let h := f.toLinearMap.comp ((X i).comp e.symm.toLinearMap)
  change h.toMatrix'.toLin' (e w) = _
  rw [Matrix.toLin'_toMatrix']
  simp [h]

def coords (p : (U → W) × (V → Y)) : Matrix (Fin r) U K × Matrix (Fin s) V K :=
  (Matrix.of fun i u => e (p.1 u) i, Matrix.of fun i v => f (p.2 v) i)

omit [Fintype U] in
theorem coord_iff (p : (U → W) × (V → Y)) :
    coords e f p ∈ RankHom.Hom A (tester e f X) ↔ p ∈ Test A X := by
  simp only [RankHom.mem_hom,mem_test]
  refine forall_congr' fun i => ?_
  rw [← Matrix.ext_iff,forall_comm]
  apply forall_congr'
  intro u
  rw [← f.injective.eq_iff,← tester_apply e f X i (p.1 u),funext_iff]
  simp [coords,Matrix.mul_apply,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]

def coordEquiv : Test A X ≃ₗ[K] RankHom.Hom A (tester e f X) where
  toFun p := ⟨_,(coord_iff e f A X p.val).mpr p.property⟩
  map_add' p q := by
    apply Subtype.ext
    ext <;> simp [coords]
  map_smul' a p := by
    apply Subtype.ext
    ext <;> simp [coords]
  invFun p := by
    let q : (U → W) × (V → Y) :=
      (fun u => e.symm fun i => p.val.1 i u,fun v => f.symm fun i => p.val.2 i v)
    refine ⟨q,(coord_iff e f A X q).mp ?_⟩
    rw [show coords e f q = p.val by ext <;> simp [coords,q]]
    exact p.property
  left_inv p := by
    apply Subtype.ext
    simp [coords]
  right_inv p := by
    apply Subtype.ext
    ext <;> simp [coords]

omit [Fintype U] in
theorem test_order [FiniteDimensional K W] [FiniteDimensional K Y]
    {A B : ι → Matrix V U K} (h : RankHom.Order A B) :
    finrank K (Test A X) ≤ finrank K (Test B X) := by
  let e : W ≃ₗ[K] (Fin (finrank K W) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  let f : Y ≃ₗ[K] (Fin (finrank K Y) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  rw [(coordEquiv e f A X).finrank_eq,(coordEquiv e f B X).finrank_eq]
  exact h _ _ _

end
end RankLoop
