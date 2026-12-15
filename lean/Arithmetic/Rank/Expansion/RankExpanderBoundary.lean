import Arithmetic.Rank.Expansion.RankExpanderRound
import Arithmetic.Rank.Expansion.RankExpanderScale

/-!
Dimension expansion to the entire lattice of reducing subspaces.
The boundary of X in direction U is its distance to UX. This equals
twice its excess dimension dim(X + UX) - dim X.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {U : ι → End ℂ V}

lemma proj_absorb {X Y : Submodule ℂ V} (h : X ≤ Y) (x : V) :
    proj X (proj Y x) = proj X x := by
  apply ext_inner_right ℂ
  intro z
  rw [proj_symm X,proj_symm X,proj_symm Y,proj_fix (h (proj_mem X _))]

lemma overlap_ge (X Y : Submodule ℂ V) :
    (finrank ℂ (X ⊓ Y : Submodule ℂ V) : ℝ) ≤ overlap X Y := by
  let Z := X ⊓ Y
  have hX : Z ≤ X := inf_le_left
  have hY : Z ≤ Y := inf_le_right
  have hz : proj X * proj Z = proj Z := LinearMap.ext fun _ => proj_fix (hX (proj_mem _ _))
  have he : overlap X Z = (finrank ℂ Z : ℝ) := by rw [overlap,hz,tr_proj]
  let b := stdOrthonormalBasis ℂ X
  change (finrank ℂ Z : ℝ) ≤ _
  rw [← he,← overlap_sum _ _ rfl b.orthonormal,← overlap_sum _ _ rfl b.orthonormal]
  apply sum_le_sum
  intro i _
  have h := proj_le Z (proj Y (b i : V))
  rw [proj_absorb hY] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h _

lemma hs2_proj_le (X Y : Submodule ℂ V) :
    hs2 (proj X - proj Y) ≤ (distance X Y : ℝ) := by
  rw [hs2_proj_sub,distance_cast,score,defect]
  linarith [overlap_ge X Y]

omit [FiniteDimensional ℂ V] in
lemma distance_comm (X Y : Submodule ℂ V) : distance X Y = distance Y X := by
  rw [distance,distance,inf_comm,add_comm]

omit [FiniteDimensional ℂ V] in
lemma distance_map {S : End ℂ V} (hs : Function.Injective S) (X Y : Submodule ℂ V) :
    distance (X.map S) (Y.map S) = distance X Y := by
  rw [distance,distance,← Submodule.map_inf S hs,
    ← (X.equivMapOfInjective S hs).finrank_eq,← (Y.equivMapOfInjective S hs).finrank_eq,
    ← ((X ⊓ Y : Submodule ℂ V).equivMapOfInjective S hs).finrank_eq]

omit [FiniteDimensional ℂ V] in
lemma boundary_map {S T : End ℂ V} (hs : Function.Injective S) (hc : Commute S T)
    (X : Submodule ℂ V) : distance (X.map S) ((X.map S).map T) = distance X (X.map T) := by
  have he : (X.map S).map T = (X.map T).map S := by
    rw [← Submodule.map_comp,← Submodule.map_comp]
    exact congrArg (fun L : End ℂ V => X.map L) hc.eq.symm
  rw [he,distance_map hs]

lemma hs2_right_unitary {T : End ℂ V} (ht : ∀ x, ‖T x‖ = ‖x‖) (B : End ℂ V) :
    hs2 (B*T) = hs2 B := by
  let e : V →ₗᵢ[ℂ] V := ⟨T,ht⟩
  let b := stdOrthonormalBasis ℂ V
  have hb : Orthonormal ℂ (fun i => e (b i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [e.inner_map_map]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  rw [hs2_basis (B*T) rfl b.orthonormal,hs2_basis B rfl hb]
  rfl

lemma hs2_commutator {T : End ℂ V} (ht : ∀ x, ‖T x‖ = ‖x‖) (X : Submodule ℂ V) :
    hs2 (T * proj X - proj X * T) ≤ (distance X (X.map T) : ℝ) := by
  let e : V →ₗᵢ[ℂ] V := ⟨T,ht⟩
  have he : T * proj X = proj (X.map T) * T := LinearMap.ext (e.map_starProjection X)
  rw [he,← sub_mul,hs2_right_unitary ht,distance_comm]
  exact hs2_proj_le _ _

def energy [Fintype ι] (U : ι → End ℂ V) (B : End ℂ V) : ℝ :=
  ∑ a, hs2 (U a * B - B * U a)
def totalBoundary [Fintype ι] (U : ι → End ℂ V) (X : Submodule ℂ V) : ℝ :=
  ∑ a, (distance X (X.map (U a)) : ℝ)

/-- The projection test follows from the usual Hilbert--Schmidt gap.
The factor in this convention is 4 times the number of generators. -/
def ProjectionGap [Fintype ι] (U : ι → End ℂ V) (κ : ℝ) : Prop :=
  ∀ X : Submodule ℂ V, ∃ A : End ℂ V, A.IsSymmetric ∧ (∀ i, Commute A (U i)) ∧
    4 * κ * Fintype.card ι * hs2 (proj X - A) ≤ energy U (proj X)

theorem expansion [Fintype ι] [Nonempty ι]
    (hu : ∀ a x, ‖U a x‖ = ‖x‖) {κ : ℝ}
    (hk : 0 < κ) (hg : ProjectionGap U κ) (X : Submodule ℂ V) :
    ∃ Y, Stable U Y ∧ 2 * κ * Fintype.card ι * (distance X Y : ℝ) ≤ totalBoundary U X := by
  have hh : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : 0 < 2 * κ * Fintype.card ι := by positivity
  suffices ∃ Y, Stable U Y ∧ (distance X Y : ℝ) ≤ totalBoundary U X / (2 * κ * Fintype.card ι) by
    obtain ⟨Y,hY,hd⟩ := this
    exact ⟨Y,hY,by rw [mul_comm]; exact (le_div_iff₀ hp).mp hd⟩
  apply orbit_round
  intro L S hs
  obtain ⟨A,hA,hc,hg'⟩ := hg (X.map S)
  obtain ⟨Y,hY,hR⟩ := round_selfadjoint hA hc (X.map S)
  refine ⟨Y,hY,(le_div_iff₀ hp).mpr ?_⟩
  have he : energy U (proj (X.map S)) ≤ totalBoundary U X := by
    unfold energy totalBoundary
    apply sum_le_sum
    intro i _
    rw [← boundary_map hs.injective (hs.central i).1 X]
    exact hs2_commutator (hu i) _
  linarith only [hg',he,mul_le_mul_of_nonneg_right hR hp.le]

end RankExpander
