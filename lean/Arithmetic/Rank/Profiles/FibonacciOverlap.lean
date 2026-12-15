import Arithmetic.Rank.Profiles.FibonacciRank

/-!
One commutator controls both the failure of a direct sum and the
change of rank under an interchange of factors. No invertibility or
idempotence is assumed.
-/

namespace FibonacciRank
open Matrix Module LinearMap

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I K

private lemma dim_image {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U : Submodule K V) (f : V →ₗ[K] V) :
    finrank K (U.map f) + finrank K (U ⊓ ker f : Submodule K V) = finrank K U := by
  have h := (f.comp U.subtype).finrank_range_add_finrank_ker
  rw [range_comp, Submodule.range_subtype, ker_comp,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

/-- The dimension contributed by adjoining W to U cannot increase
after applying the same linear map to both spaces. -/
lemma adjoining {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U W : Submodule K V) (f : V →ₗ[K] V) :
    finrank K ((U ⊔ W : Submodule K V).map f) + finrank K (U ⊓ W : Submodule K V) ≤
      finrank K (U.map f) + finrank K W := by
  have h := Submodule.finrank_mono
    (show U ⊓ ker f ≤ (U ⊔ W) ⊓ ker f from inf_le_inf le_sup_left le_rfl)
  have a := dim_image U f
  have b := dim_image (U ⊔ W) f
  have c := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

/-- At most one copy of the commutator rank is needed in the sum. -/
theorem overlap (P E R : M) :
    (P*E).rank + (P*(1-E)).rank + (R*(E*P)).rank ≤
      P.rank + (R*(P*E)).rank + (E*E-E).rank + (P*E-E*P).rank := by
  let U := range (P*E).mulVecLin
  let V := range (P*(1-E)).mulVecLin
  let W := range (P*E-E*P).mulVecLin
  let D := range (P*(E*E-E)).mulVecLin
  have hsum : U ⊔ V ≤ range P.mulVecLin := by
    unfold U V
    rw [mulVecLin_mul, mulVecLin_mul]
    exact sup_le (range_comp_le_range _ _) (range_comp_le_range _ _)
  have idc (x : I → K) :
      (P*E-E*P).mulVecLin x + (E*P).mulVecLin x = (P*E).mulVecLin x := by
    rw [← LinearMap.add_apply, ← mulVecLin_add, sub_add_cancel]
  have hint : U ⊓ V ≤ (U ⊓ W) ⊔ D := by
    intro z hz
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := Submodule.mem_inf.mp hz
    let w := E.mulVecLin a - (1-E).mulVecLin b
    have hPw : P.mulVecLin w = 0 := by
      rw [mulVecLin_mul, LinearMap.comp_apply] at ha hb
      unfold w
      rw [map_sub, ha, hb, sub_self]
    have hw : (P*E-E*P).mulVecLin w = (P*E).mulVecLin w := by
      simpa only [mulVecLin_mul E P, LinearMap.comp_apply, hPw, map_zero, add_zero] using idc w
    apply Submodule.mem_sup.mpr
    refine ⟨_, Submodule.mem_inf.mpr ⟨⟨w,rfl⟩,⟨w,hw⟩⟩, _, ⟨-(a+b),rfl⟩, ?_⟩
    have hg : (P*E).mulVecLin w = z + (P*(E*E-E)).mulVecLin (a+b) := by
      dsimp only [w]
      rw [map_sub, ← LinearMap.comp_apply, ← mulVecLin_mul, ← LinearMap.comp_apply, ← mulVecLin_mul,
        show P*E*E = P*E + P*(E*E-E) by noncomm_ring,
        show P*E*(1-E) = -(P*(E*E-E)) by noncomm_ring, mulVecLin_add, LinearMap.add_apply, ha]
      have hzero : (-(P*(E*E-E))).mulVecLin b + (P*(E*E-E)).mulVecLin b = 0 := by
        rw [← LinearMap.add_apply, ← mulVecLin_add, neg_add_cancel]
        simp
      rw [map_add, eq_neg_of_add_eq_zero_left hzero, sub_neg_eq_add, add_assoc]
    rw [hg, map_neg, add_neg_cancel_right]
  have hEP : range (E*P).mulVecLin ≤ U ⊔ W := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨x,rfl⟩, _, ⟨-x,rfl⟩, by
      rw [map_neg, ← idc x, add_comm _ ((E*P).mulVecLin x), add_neg_cancel_right]⟩
  have h1 := Submodule.finrank_mono hsum
  have h2 := Submodule.finrank_mono hint
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq U V
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ W) D
  have h5 := adjoining U W R.mulVecLin
  have h6 := Submodule.finrank_mono (Submodule.map_mono (f := R.mulVecLin) hEP)
  have h7 : finrank K D ≤ (E*E-E).rank := rank_mul_le_right _ _
  unfold Matrix.rank at h7 ⊢
  rw [mulVecLin_mul R,
    mulVecLin_mul R, range_comp, range_comp]
  change finrank K U + finrank K V + _ ≤ finrank K (range P.mulVecLin) +
    finrank K (U.map R.mulVecLin) + _ + finrank K W
  omega

end FibonacciRank
