import Arithmetic.Arrangements.Curves.ElmKrull

/-! Pointwise reduction of a linear system in Hom spaces. -/
noncomputable section
namespace Elm.Affine
open Module LinearMap
variable {A V W : Type} [CommRing A] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] (I : Ideal A)

theorem pair {v : V} {w : W} (hv : v ∈ (I • ⊤ : Submodule A V))
    (hw : w ∈ (I • ⊤ : Submodule A W)) : (v,w) ∈ (I • ⊤ : Submodule A (V × W)) := by
  simpa using (I • ⊤ : Submodule A (V × W)).add_mem (transport (inl A V W) hv)
    (transport (inr A V W) hw)

theorem many {ι : Type} [Fintype ι] (x : ι → V) (h : ∀ i, x i ∈ (I • ⊤ : Submodule A V)) :
    x ∈ (I • ⊤ : Submodule A (ι → V)) := by
  classical
  have he : x = ∑ i, LinearMap.single A (fun _ : ι => V) i (x i) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => transport _ (h i))

variable {K D : Type} [Field K] [Algebra K A] [Module K V] [IsScalarTower K A V]
  [AddCommGroup D] [Module K D] [Module.Finite K D]

theorem finite_linear [IsNoetherianRing A] [Module.Finite A V] :
    Module.Finite A (D →ₗ[K] V) := by
  let b := Module.finBasis K D
  let f : (D →ₗ[K] V) →ₗ[A] (Fin (finrank K D) → V) :=
    { toFun := fun l i => l (b i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact Module.Finite.of_injective f (fun _ _ h => b.ext fun i => congrFun h i)

def times (φ : D →ₗ[K] K) : V →ₗ[A] D →ₗ[K] V where
  toFun v := (toSpanSingleton K V v).comp φ
  map_add' v w := LinearMap.ext (fun d => smul_add (φ d) v w)
  map_smul' r v := LinearMap.ext (fun d => smul_comm (φ d) r v)

theorem coordinates (f : D →ₗ[K] V) (h : ∀ d, f d ∈ (I • ⊤ : Submodule A V)) :
    f ∈ (I • ⊤ : Submodule A (D →ₗ[K] V)) := by
  let b := Module.finBasis K D
  have he : f = ∑ i, times (A:=A) (b.coord i) (f (b i)) := by
    apply LinearMap.ext
    intro d
    rw [LinearMap.sum_apply]
    change f d = ∑ i, b.repr d i • f (b i)
    conv => lhs; rw [← b.sum_repr d,map_sum]
    simp only [map_smul]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => transport _ (h (b i)))

end Elm.Affine
