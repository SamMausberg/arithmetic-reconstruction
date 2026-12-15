import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod

/-!
Dimension estimates for a pair of spaces packed into a third by a
linear map with a left inverse on a specified subspace.
-/

namespace RankClock
open Module LinearMap

variable {K W Y : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup Y]
  [Module K Y]

noncomputable section

def eig (H : End K W) (a : K) : Submodule K W := LinearMap.ker (H - a • 1)

def fixed (A : End K W) := eig A 1

@[simp] theorem mem_eig {H : End K W} {x : W} {a : K} :
    x ∈ eig H a ↔ H x = a • x := by
  simp [eig,LinearMap.mem_ker,sub_eq_zero]

@[simp] theorem mem_fixed {A : End K W} {x : W} :
    x ∈ fixed A ↔ A x = x := by simp [fixed]

theorem dim_product (S T : Submodule K W) [FiniteDimensional K W] :
    finrank K (S.prod T) = finrank K S + finrank K T := by
  let f : S × T →ₗ[K] W × W := S.subtype.prodMap T.subtype
  have h : LinearMap.range f = S.prod T := by
    apply le_antisymm
    · rintro _ ⟨⟨x,y⟩,rfl⟩
      exact ⟨x.2,y.2⟩
    · rintro ⟨x,y⟩ ⟨hx,hy⟩
      exact ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  rw [← h, LinearMap.finrank_range_of_inj hi, finrank_prod]

variable [FiniteDimensional K W] [FiniteDimensional K Y]

theorem dim_restrict (S G : Submodule K W) :
    finrank K S ≤ finrank K (S ⊓ G : Submodule K W) +
      (finrank K W - finrank K G) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S G
  have hs := Submodule.finrank_le (S ⊔ G)
  omega

theorem pack_with_subspace
    (S T : Submodule K W) (H G : Submodule K Y) (hgh : G ≤ H)
    (U : W × W →ₗ[K] Y) (J : Y →ₗ[K] W × W)
    (undo : ∀ x ∈ S, ∀ y ∈ S, J (U (x,y)) = (x,y))
    (into : ∀ x ∈ S, ∀ y ∈ S, U (x,y) ∈ H)
    (good : ∀ x ∈ S, ∀ y ∈ S, U (x,y) ∈ G → x ∈ T ∧ y ∈ T) :
    2*finrank K S ≤ finrank K H ∧
    2*finrank K S + finrank K G ≤ finrank K H + 2*finrank K T := by
  let f (R : Submodule K W) : R × R →ₗ[K] Y :=
    U.comp (R.subtype.prodMap R.subtype)
  let R := LinearMap.range (f S)
  have hinj : Function.Injective (f S) := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    have e := congrArg J h
    change J (U (x.val,y.val)) = J (U (x'.val,y'.val)) at e
    rw [undo _ x.property _ y.property, undo _ x'.property _ y'.property] at e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  have hr : finrank K R = 2 * finrank K S := by
    unfold R
    rw [LinearMap.finrank_range_of_inj hinj,finrank_prod,two_mul]
  have h₁ : R ≤ H := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact into x x.property y y.property
  have h₂ : R ⊓ G ≤ LinearMap.range (f T) := by
    rintro _ ⟨⟨⟨x,y⟩,rfl⟩,hg⟩
    obtain ⟨hx,hy⟩ := good x x.property y y.property hg
    exact ⟨(⟨x.val,hx⟩,⟨y.val,hy⟩),rfl⟩
  have hi := (Submodule.finrank_mono h₂).trans (LinearMap.finrank_range_le (f T))
  rw [finrank_prod] at hi
  have h₃ := Submodule.finrank_mono h₁
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq R G
  have h₅ := Submodule.finrank_mono (sup_le h₁ hgh)
  omega

end
end RankClock
