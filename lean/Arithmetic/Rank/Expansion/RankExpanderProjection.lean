import Arithmetic.Rank.Expansion.RankExpanderLower

/-!
Trace geometry of two orthogonal projections and the commutant.
All traces and all squared Hilbert--Schmidt norms are unnormalized.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {n : ℕ}

def proj (X : Submodule ℂ V) : End ℂ V := X.starProjection.toLinearMap
def tr (T : End ℂ V) : ℝ := (LinearMap.trace ℂ V T).re
def overlap (X Y : Submodule ℂ V) := tr (proj X * proj Y)
def score (X Y : Submodule ℂ V) := 2 * overlap X Y - (finrank ℂ Y : ℝ)
def hs2 (T : End ℂ V) := tr (T.adjoint * T)

lemma proj_mem (X : Submodule ℂ V) (x : V) : proj X x ∈ X := X.starProjection_apply_mem _
lemma proj_fix {X : Submodule ℂ V} {x : V} (hx : x ∈ X) : proj X x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx
lemma proj_zero {X : Submodule ℂ V} {x : V} (hx : x ∈ Xᗮ) : proj X x = 0 :=
  X.starProjection_apply_eq_zero_iff.mpr hx
lemma proj_le (X : Submodule ℂ V) (x : V) : ‖proj X x‖ ≤ ‖x‖ := X.norm_starProjection_apply_le _
lemma proj_symm (X : Submodule ℂ V) : (proj X).IsSymmetric := X.starProjection_isSymmetric
@[simp] lemma adjoint_proj (X : Submodule ℂ V) : (proj X).adjoint = proj X :=
  (proj_symm X).adjoint_eq
@[simp] lemma proj_sq (X : Submodule ℂ V) : proj X * proj X = proj X :=
  LinearMap.ext fun _ => proj_fix (proj_mem _ _)
lemma proj_inner (X : Submodule ℂ V) (x : V) :
    (⟪x,proj X x⟫_ℂ).re = ‖proj X x‖ ^ 2 := by
  rw [← proj_symm X x x]
  exact X.re_inner_starProjection_eq_normSq x

lemma Stable.central {U : ι → End ℂ V} {X : Submodule ℂ V}
    (h : Stable U X) : Central U (proj X) := by
  intro a
  have hc : Commute (proj X) (U a) := by
    apply LinearMap.ext
    intro x
    change X.starProjection (U a x) = U a (X.starProjection x)
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact (h a _ (X.starProjection_apply_mem x)).1
    · intro w hw
      rw [← map_sub,← LinearMap.adjoint_inner_right]
      exact X.starProjection_inner_eq_zero x _ (h a w hw).2
  refine ⟨hc,?_⟩
  simpa only [LinearMap.star_eq_adjoint,adjoint_proj] using hc.star_star

omit [FiniteDimensional ℂ V] in
lemma tr_sub (S T : End ℂ V) : tr (S - T) = tr S - tr T := by
  simp only [tr,map_sub,Complex.sub_re]
omit [FiniteDimensional ℂ V] in
lemma tr_add (S T : End ℂ V) : tr (S + T) = tr S + tr T := by
  simp only [tr,map_add,Complex.add_re]
omit [FiniteDimensional ℂ V] in
lemma tr_comm (S T : End ℂ V) : tr (S*T) = tr (T*S) :=
  by rw [tr,tr,LinearMap.trace_mul_comm]

lemma tr_basis (T : End ℂ V) {b : Fin n → V}
    (hn : finrank ℂ V = n) (hb : Orthonormal ℂ b) :
    tr T = ∑ i, (⟪b i,T (b i)⟫_ℂ).re := by
  have ht : ⊤ ≤ Submodule.span ℂ (Set.range b) := by
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hb.linearIndependent,Fintype.card_fin,hn]
  rw [tr,LinearMap.trace_eq_sum_inner T (OrthonormalBasis.mk hb ht),Complex.re_sum]
  simp only [OrthonormalBasis.coe_mk]

lemma hs2_basis (T : End ℂ V) {b : Fin n → V}
    (hn : finrank ℂ V = n) (hb : Orthonormal ℂ b) :
    hs2 T = ∑ i, ‖T (b i)‖ ^ 2 := by
  rw [hs2,tr_basis _ hn hb]
  apply sum_congr rfl
  intro i _
  rw [Module.End.mul_apply,LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

lemma tr_proj (X : Submodule ℂ V) : tr (proj X) = finrank ℂ X := by
  let π := X.orthogonalProjection.toLinearMap
  have he : π.comp X.subtype = LinearMap.id := by
    ext x
    exact proj_fix x.property
  change (LinearMap.trace ℂ V (X.subtype.comp π)).re = _
  rw [LinearMap.trace_comp_comm',he,LinearMap.trace_id]
  simp

lemma proj_sum (X : Submodule ℂ V) {b : Fin n → V}
    (hn : finrank ℂ V = n) (hb : Orthonormal ℂ b) :
    (∑ i, ‖proj X (b i)‖ ^ 2) = finrank ℂ X := by
  rw [← tr_proj,tr_basis _ hn hb]
  simp only [proj_inner]

lemma overlap_sum (X Y : Submodule ℂ V) {b : Fin n → X}
    (hn : finrank ℂ X = n) (hb : Orthonormal ℂ b) :
    (∑ i, ‖proj Y (b i : V)‖ ^ 2) = overlap X Y := by
  let π := X.orthogonalProjection.toLinearMap
  have he : overlap X Y = tr ((π.comp (proj Y)).comp X.subtype) := by
    change (LinearMap.trace ℂ V (X.subtype.comp (π.comp (proj Y)))).re = _
    rw [LinearMap.trace_comp_comm']
    rfl
  rw [he,tr_basis _ hn hb]
  apply sum_congr rfl
  intro i _
  change _ = (⟪b i,X.orthogonalProjection (proj Y (b i : V))⟫_ℂ).re
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_left,proj_inner]

lemma overlap_le (X Y : Submodule ℂ V) : overlap X Y ≤ finrank ℂ V := by
  let b := stdOrthonormalBasis ℂ X
  rw [← overlap_sum _ _ rfl b.orthonormal]
  calc
    _ ≤ ∑ _ : Fin (finrank ℂ X), (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      have h : ‖proj Y (b i : V)‖ ≤ 1 := (proj_le _ _).trans_eq (b.norm_eq_one i)
      nlinarith [norm_nonneg (proj Y (b i : V))]
    _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ) |>.mpr X.finrank_le)

lemma hs2_proj_sub (X Y : Submodule ℂ V) :
    hs2 (proj X - proj Y) = (finrank ℂ X : ℝ) - score X Y := by
  unfold hs2 score overlap
  rw [map_sub,adjoint_proj,adjoint_proj,sub_mul,mul_sub,mul_sub,
    proj_sq,proj_sq,tr_sub,tr_sub,tr_sub,tr_proj,tr_proj,tr_comm (proj Y)]
  ring

end RankExpander
