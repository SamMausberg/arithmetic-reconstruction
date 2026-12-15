import Arithmetic.Rank.Expansion.RankExpanderDirected

/-!
A quadratic trace condition is preserved on the entire centralizer orbit
of a graph commuting with the imbalance between incoming and outgoing
mass. This suffices to control the one-sided rank boundary.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V W ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

lemma tr_range {D : End ℂ V} {T : End ℂ W} {J : V →ₗ[ℂ] W}
    (h : Function.Injective J) (he : ∀ x, T (J x) = J (D x)) :
    tr (proj (LinearMap.range J) * T) = tr D := by
  let e := LinearEquiv.ofInjective J h
  let L := e.symm.toLinearMap.comp (LinearMap.range J).orthogonalProjection.toLinearMap
  have hp : proj (LinearMap.range J) = J.comp L := by
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (e.apply_symm_apply ((LinearMap.range J).orthogonalProjection x)).symm
  have hl : ∀ x, L (J x) = x := by
    intro x
    apply h
    exact (DFunLike.congr_fun hp (J x)).symm.trans (proj_fix (LinearMap.mem_range_self J x))
  have hm : (L.comp T).comp J = D :=
    LinearMap.ext fun x => by rw [LinearMap.comp_apply,LinearMap.comp_apply,he,hl]
  rw [hp]
  change (LinearMap.trace ℂ W (J.comp (L.comp T))).re = _
  rw [LinearMap.trace_comp_comm',hm]
  rfl

variable [Fintype ι] {U : ι → End ℂ V} {m : ℝ}

lemma graph_moment {A : End ℂ V} (ha : Commute A (moment U)) {S : End ℂ (Double V)}
    (hs : Function.Injective S) (hc : Central (doubled U) S) :
    tr (proj ((asGraph A).map S) * moment (doubled U)) = 0 := by
  let j : V →ₗ[ℂ] Double V := LinearMap.id.prod A
  have hj : Function.Injective j := fun _ _ h => congrArg (fun z : Double V => z.fst) h
  have hr : LinearMap.range (S.comp j) = (asGraph A).map S := by
    rw [LinearMap.range_comp]
    exact congrArg (fun X : Submodule ℂ (Double V) => X.map S)
      (LinearMap.graph_eq_range_prod A).symm
  have hj' : ∀ x, moment (doubled U) (j x) = j (moment U x) := by
    intro x
    rw [moment_double]
    exact Prod.ext rfl (DFunLike.congr_fun ha.eq.symm _)
  have he : ∀ x, moment (doubled U) ((S.comp j) x) = (S.comp j) (moment U x) := by
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← hj']
    exact DFunLike.congr_fun hc.moment_commute.eq.symm _
  rw [← hr,tr_range (J := S.comp j) (D := moment U) (T := moment (doubled U)) (hs.comp hj) he,tr_moment]

lemma tr_outgoing (U : ι → End ℂ V) (X : Submodule ℂ V) :
    tr (proj X * outgoing U) = ∑ i, hs2 (U i * proj X) := by
  unfold tr outgoing
  rw [mul_sum,map_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [hs2,tr,adjoint_mul,adjoint_proj]
  conv_rhs => rw [← mul_assoc,LinearMap.trace_mul_comm,← mul_assoc,← mul_assoc,proj_sq,mul_assoc]

lemma tr_incoming (U : ι → End ℂ V) (X : Submodule ℂ V) :
    tr (proj X * incoming U) = ∑ i, hs2 (proj X * U i) := by
  have h := tr_outgoing (fun i => (U i).adjoint) X
  have he : ∀ i, hs2 ((U i).adjoint * proj X) = hs2 (proj X * U i) := by
    intro i
    rw [← hs2_adjoint (proj X * U i),adjoint_mul,adjoint_proj]
  simpa only [incoming,outgoing,LinearMap.adjoint_adjoint,he] using h

lemma energy_balance (U : ι → End ℂ V) (X : Submodule ℂ V)
    (ht : tr (proj X * moment U) = 0) :
    (∑ i, hs2 (proj X * U i)) = ∑ i, hs2 (U i * proj X) := by
  rw [moment,mul_sub,tr_sub,tr_incoming,tr_outgoing] at ht
  exact sub_eq_zero.mp ht

lemma hs2_nested {X Y : Submodule ℂ V} (hx : X ≤ Y) :
    hs2 (proj Y - proj X) = (finrank ℂ Y : ℝ) - finrank ℂ X := by
  have he : proj Y * proj X = proj X := LinearMap.ext fun _ => proj_fix (hx (proj_mem _ _))
  rw [hs2_proj_sub,score,overlap,he,tr_proj]
  ring

lemma energy_leakage {X Y : Submodule ℂ V} (hx : X ≤ Y)
    (hu : ∀ i x, x ∈ X → U i x ∈ Y) (ht : tr (proj X * moment U) = 0)
    (hb : RowBound U m) :
    energy U (proj X) ≤ 2 * m * ((finrank ℂ Y : ℝ) - finrank ℂ X) := by
  have h1 := sum_congr (rfl : (univ : Finset ι) = univ) (fun i _ => hs2_comm_proj X (U i))
  have h2 := sum_le_sum (s := univ) (fun i _ => hs2_containment X Y hx (U i) (hu i))
  have h3 : ∀ i, hs2 ((proj Y - proj X) * U i) + hs2 (proj X * U i) =
      hs2 (proj Y * U i) := by
    intro i
    have he : proj X * (proj Y * U i) = proj X * U i :=
      LinearMap.ext fun _ => proj_absorb hx _
    rw [sub_mul,← he,hs2_split_left]
  have h4 := sum_congr (rfl : (univ : Finset ι) = univ) (fun i _ => h3 i)
  have h5 := hb.charge (proj Y - proj X)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib] at h1
  rw [sum_add_distrib,sum_add_distrib] at h2
  rw [sum_add_distrib] at h4
  rw [hs2_nested hx] at h5
  unfold energy
  linarith only [h1,h2,h4,h5,energy_balance U X ht]

end RankExpander
