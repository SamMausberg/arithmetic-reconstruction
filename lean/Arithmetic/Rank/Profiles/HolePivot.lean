import Arithmetic.Rank.Profiles.HoleStrip

/-! Eliminating an identity pivot, with arbitrary rectangular strips. -/
noncomputable section
namespace IndependentHoles
open RankGap.Transfer Module LinearMap

variable {K P V W : Type} [Field K] [AddCommGroup P] [Module K P]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def pivot (B : V →ₗ[K] P) (A : P →ₗ[K] W) (D : V →ₗ[K] W) : P × V →ₗ[K] P × W :=
  (LinearMap.fst K P V + B.comp (LinearMap.snd K P V)).prod
    (A.comp (LinearMap.fst K P V) + D.comp (LinearMap.snd K P V))

theorem pivot_rank [FiniteDimensional K P] [FiniteDimensional K W]
    (B : V →ₗ[K] P) (A : P →ₗ[K] W) (D : V →ₗ[K] W) :
    rk (pivot B A D) = finrank K P + rk (D - A.comp B) := by
  let F := pivot B A D
  let p := LinearMap.fst K P W
  let G := D - A.comp B
  let e : (LinearMap.range G) →ₗ[K] P × W :=
    (LinearMap.inr K P W).comp (LinearMap.range G).subtype
  have inj : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Prod.snd h)
  have hp : LinearMap.range (p.comp F) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    exact ⟨(x,0),by change x + B 0 = x; rw [map_zero,add_zero]⟩
  have he : LinearMap.range F ⊓ ker p = LinearMap.range e := by
    apply le_antisymm
    · rintro _ ⟨⟨⟨x,y⟩,rfl⟩,h⟩
      change x + B y = 0 at h
      refine ⟨⟨_,⟨y,rfl⟩⟩,Prod.ext h.symm ?_⟩
      change D y - A (B y) = A x + D y
      rw [eq_neg_of_add_eq_zero_left h,map_neg,sub_eq_add_neg,add_comm]
    · rintro _ ⟨⟨_,⟨y,rfl⟩⟩,rfl⟩
      refine ⟨⟨(-B y,y),Prod.ext (neg_add_cancel _) ?_⟩,rfl⟩
      change A (-B y) + D y = D y - A (B y)
      rw [map_neg,sub_eq_add_neg,add_comm]
  have e1 := image_dim (LinearMap.range F) p
  rw [←LinearMap.range_comp,hp,finrank_top,he,LinearMap.finrank_range_of_inj inj] at e1
  exact e1.symm

end IndependentHoles
