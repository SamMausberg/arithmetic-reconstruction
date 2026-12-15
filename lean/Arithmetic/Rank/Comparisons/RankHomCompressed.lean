import Arithmetic.Rank.Comparisons.RankHomInduce

/-! Nullity of the lifted pencil equals nullity on the chain. -/
namespace RankHom.Three
open Module LinearMap
noncomputable section
open Classical
variable {K : Type*} [Field K] {U Y Z P : Type} {m : ℕ}
  [Fintype U] [Fintype Z] [Fintype P]
  {T : Fin 3 → Matrix Y Z K} (e : (P → K) ≃ₗ[K] chain m T)
  (A B : Ports m → Matrix U U K)

theorem mem_spread (x : U × P → K) :
    spread e U x ∈ ker (pencil (lift A) T).mulVecLin ↔
      x ∈ ker (pencil A (induced e)).mulVecLin := by
  rw [mem_ker,mem_ker]
  constructor
  · intro h
    funext ⟨u,y⟩
    rw [← spread_value,h,Pi.zero_apply,Pi.zero_apply]
  · intro h
    funext ⟨⟨u,i⟩,y⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [spread_value,h,Pi.zero_apply,Pi.zero_apply]
    · exact spread_chain _ _ _ _ _ _

theorem nullity : finrank K (ker (pencil (lift A) T).mulVecLin) =
    finrank K (ker (pencil A (induced e)).mulVecLin) := by
  let S := ker (pencil A (induced e)).mulVecLin
  let g := (spread e U).comp S.subtype
  have hg : Function.Injective g := (spread_inj e).comp S.subtype_injective
  have hr : range g = ker (pencil (lift A) T).mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact (mem_spread _ _ _).mpr x.property
    · intro x hx
      obtain ⟨a,rfl⟩ := spread_preimage e A x hx
      exact ⟨⟨a,(mem_spread _ _ _).mp hx⟩,rfl⟩
  rw [← hr]
  exact finrank_range_of_inj hg

theorem compare :
    (pencil (lift B) T).rank ≤ (pencil (lift A) T).rank ↔
      (pencil B (induced e)).rank ≤ (pencil A (induced e)).rank := by
  have h₁ := (pencil (lift A) T).mulVecLin.finrank_range_add_finrank_ker
  have h₂ := (pencil (lift B) T).mulVecLin.finrank_range_add_finrank_ker
  have h₃ := (pencil A (induced e)).mulVecLin.finrank_range_add_finrank_ker
  have h₄ := (pencil B (induced e)).mulVecLin.finrank_range_add_finrank_ker
  rw [nullity e] at h₁ h₂
  unfold Matrix.rank
  omega

theorem forward (h : Pencils A B) : Pencils (lift A) (lift B) := by
  intro Y Z _ _ T
  let n := finrank K (chain m T)
  let e : (Fin n → K) ≃ₗ[K] chain m T := LinearEquiv.ofFinrankEq _ _ (by simp [n])
  exact (compare e A B).mpr (h _ _ _)

end
end RankHom.Three
