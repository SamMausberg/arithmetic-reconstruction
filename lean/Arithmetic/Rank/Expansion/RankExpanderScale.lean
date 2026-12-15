import Arithmetic.Rank.Expansion.RankExpanderShrink

/-!
The scaling step. Failure to reduce the overlap score leads to
linearly decreasing potential with a slope incompatible with the lower
bound furnished by compactness of singular flags.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {U : ι → End ℂ V}

lemma Scale.one (U : ι → End ℂ V) : Scale U 0 1 := by
  exact ⟨le_rfl,fun _ _ h => h,fun _ => ⟨Commute.one_left _,Commute.one_left _⟩,
    fun _ => le_rfl,fun _ _ => (sub_self _).le⟩

lemma Scale.mul {S T : End ℂ V} {L M : ℝ} (hS : Scale U L S) (hT : Scale U M T) :
    Scale U (L+M) (T*S) := by
  refine ⟨add_nonneg hS.positive hT.positive,hT.injective.comp hS.injective,?_,
    fun x => (hT.contraction _).trans (hS.contraction x),?_⟩
  · exact fun i => ⟨(hT.central i).1.mul_left (hS.central i).1,
      (hT.central i).2.mul_left (hS.central i).2⟩
  · intro x hx
    have hy : S x ≠ 0 := fun h => hx (hS.injective (h.trans (map_zero S).symm))
    rw [Module.End.mul_apply]
    linarith [hS.bound x hx,hT.bound _ hy]

lemma shrink_potential (X Y : Submodule ℂ V) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    potential (shrink Y t) X ≤ -(t/(1-t)) * (score X Y - 3*t*finrank ℂ V) := by
  have ha := vol_shrink_on X Y ht ht'
  have hb := mul_le_mul_of_nonneg_right (log_shrink_cost ht')
    (Nat.cast_nonneg (α := ℝ) (finrank ℂ Y))
  have hc : 0 ≤ 3*t-t^2 := by nlinarith
  have hn : 0 ≤ (finrank ℂ V : ℝ) := Nat.cast_nonneg _
  have hd : (3*t - t^2) * overlap X Y ≤ 3*t * finrank ℂ V :=
    (mul_le_mul_of_nonneg_left (overlap_le X Y) hc).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hn)
  rw [potential,vol_shrink Y ht ht',score]
  have he : 2*t - t^2 = t/(1-t) * (2 - (3*t - t^2)) := by
    have hn' := (sub_pos.mpr ht').ne'
    field_simp
    ring
  rw [he] at ha
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hd (div_pos ht (sub_pos.mpr ht')).le]

theorem score_approx {D : ℝ} {X : Submodule ℂ V}
    (hd : ∀ Y, Stable U Y → defect X Y ≤ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L S, Scale U L S ∧ ∀ Y, Stable U Y → score (X.map S) Y < D + δ := by
  obtain ⟨C,hC⟩ := potential_lower hd
  let n : ℝ := finrank ℂ V
  have hn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨t,ht,hmin⟩ := exists_between
    (lt_min (show (0:ℝ) < 1 from one_pos) (show 0 < δ/(6*(n+1)) by positivity))
  have ht' := lt_of_lt_of_le hmin (min_le_left _ _)
  have he : 3*t*n < δ/2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 6*(n+1))).mp
      (lt_of_lt_of_le hmin (min_le_right _ _))
    linarith
  let a := t/(1-t)
  have ha : 0 < a := div_pos ht (sub_pos.mpr ht')
  by_contra! h
  have hi : ∀ k : ℕ, ∃ S, Scale U (k*a) S ∧ potential S X ≤ -(k*a) * (D+δ/2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨1,by simpa using Scale.one U,?_⟩
      simp [potential_one]
    | succ k ih =>
      obtain ⟨S,hS,hF⟩ := ih
      obtain ⟨Y,hY,hs⟩ := h _ S hS
      have hT := scale_shrink hY ht ht'
      refine ⟨shrink Y t * S,?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul]
        exact hS.mul hT
      · have hstep : potential (shrink Y t) (X.map S) ≤ -a * (D + δ/2) := by
          refine (shrink_potential _ _ ht ht').trans ?_
          apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha.le)
          change D + δ/2 ≤ score (X.map S) Y - 3*t*n
          linarith
        rw [potential_mul hS.injective hT.injective,Nat.cast_succ]
        linarith only [hstep,hF]
  obtain ⟨k,hk⟩ := exists_nat_gt (C/(a*(δ/2)))
  obtain ⟨S,hS,hF⟩ := hi k
  have hlt := (div_lt_iff₀ (by positivity : 0 < a*(δ/2))).mp hk
  linarith only [hC _ S hS,hF,hlt]

def distance (X Y : Submodule ℂ V) : ℕ :=
  finrank ℂ X + finrank ℂ Y - 2 * finrank ℂ (X ⊓ Y : Submodule ℂ V)

lemma distance_cast (X Y : Submodule ℂ V) :
    (distance X Y : ℝ) = (finrank ℂ X : ℝ) - defect X Y := by
  have h1 := Submodule.finrank_mono (show (X ⊓ Y : Submodule ℂ V) ≤ X from inf_le_left)
  have h2 := Submodule.finrank_mono (show (X ⊓ Y : Submodule ℂ V) ≤ Y from inf_le_right)
  rw [distance,defect,Nat.cast_sub (by omega)]
  push_cast
  ring

lemma stable_bot (U : ι → End ℂ V) : Stable U ⊥ := by
  intro a x hx
  simp only [Submodule.mem_bot] at *
  simp [hx]

lemma nearest (U : ι → End ℂ V) (X : Submodule ℂ V) :
    ∃ Y, Stable U Y ∧ ∀ Z, Stable U Z → distance X Y ≤ distance X Z := by
  classical
  have h : ∃ d : ℕ, ∃ Y, Stable U Y ∧ distance X Y = d :=
    ⟨_,⊥,stable_bot U,rfl⟩
  obtain ⟨Y,hY,he⟩ := Nat.find_spec h
  refine ⟨Y,hY,?_⟩
  intro Z hZ
  rw [he]
  exact Nat.find_min' h ⟨Z,hZ,rfl⟩

/-- Uniform Hilbert--Schmidt rounding on a commutant orbit implies
rank rounding on the original subspace without any change of constant. -/
theorem orbit_round {X : Submodule ℂ V} {C : ℝ}
    (h : ∀ L S, Scale U L S → ∃ Z, Stable U Z ∧ hs2 (proj (X.map S) - proj Z) ≤ C) :
    ∃ Y, Stable U Y ∧ (distance X Y : ℝ) ≤ C := by
  obtain ⟨Y,hY,hmin⟩ := nearest U X
  refine ⟨Y,hY,?_⟩
  have hd : ∀ Z, Stable U Z → defect X Z ≤ defect X Y := by
    intro Z hZ
    have he : (distance X Y : ℝ) ≤ distance X Z := by exact_mod_cast hmin Z hZ
    rw [distance_cast,distance_cast] at he
    linarith
  rw [distance_cast]
  by_contra! hn
  obtain ⟨L,S,hS,hs⟩ := score_approx hd (sub_pos.mpr hn)
  obtain ⟨Z,hZ,hc⟩ := h L S hS
  have he := (X.equivMapOfInjective S hS.injective).finrank_eq
  rw [hs2_proj_sub,← he] at hc
  linarith [hs Z hZ]

end RankExpander
