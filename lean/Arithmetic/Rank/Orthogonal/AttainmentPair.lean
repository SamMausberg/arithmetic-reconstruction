import Arithmetic.Rank.Profiles.ProfileTheorem
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two sets of attaining sizes

The numerical step of Corollary 112.6. The maximum in Proposition 112.4
allows two independent sets of attaining sizes at unequal rational rates,
subject to the two denominator conditions. At equal rates the second set
must lie in the first. The graph and contraction constructions are in the text.
-/

namespace AttainmentPair

open Profile

noncomputable section

def cost (b : ℕ) (S : Set ℕ) (n : ℕ) := b * n + indicator S n

private theorem penalty_le (S : Set ℕ) (n : ℕ) : indicator S n ≤ 1 := by
  classical
  unfold indicator
  split <;> simp

/-- Pointwise order is exactly the necessary condition for the maximum
in the two-cost formula to have the prescribed second value. -/
theorem ordered_iff (b d : ℕ) (S T : Set ℕ) (hS : 0 ∈ S) :
    (∀ n : ℕ, 0 < n → cost b S n ≤ cost (b + d) T n) ↔ 0 < d ∨ T ⊆ S := by
  constructor
  · intro h
    by_cases hd : d = 0
    · subst d
      right
      intro n hn
      by_cases hn0 : n = 0
      · exact hn0.symm ▸ hS
      have hn' := h n (Nat.pos_of_ne_zero hn0)
      simp only [cost, add_zero, indicator_zero.mpr hn] at hn'
      exact indicator_zero.mp (by omega)
    · exact Or.inl (Nat.pos_of_ne_zero hd)
  · intro h n hn
    rw [cost, cost, Nat.add_mul]
    have hu := penalty_le S n
    rcases h with hd | hs
    · have hp := Nat.mul_pos hd hn
      omega
    by_cases ht : n ∈ T
    · rw [indicator_zero.mpr (hs ht)]
      omega
    have ht' := mt indicator_zero.mp ht
    omega

theorem two_costs (b d : ℕ) (S T : Set ℕ) (hS : 0 ∈ S) (h : 0 < d ∨ T ⊆ S)
    (n : ℕ) (hn : 0 < n) :
    b * n + max (indicator S n) (d * n + indicator T n) = cost (b + d) T n := by
  have he := (ordered_iff b d S T hS).mpr h n hn
  rw [cost, cost, Nat.add_mul] at he
  rw [max_eq_right (by omega), cost, Nat.add_mul, add_assoc]

theorem attains_iff (b : ℕ) (S : Set ℕ) (n : ℕ) (hn : 0 < n) :
    (cost b S n : ℝ) / n = b ↔ n ∈ S := by
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')]
  have he : (cost b S n : ℝ) = b * (n : ℝ) + indicator S n := by simp [cost]
  rw [he, add_eq_left, Nat.cast_eq_zero, indicator_zero]

theorem rate (b : ℕ) (S : Set ℕ) :
    IsGLB {x : ℝ | ∃ n : ℕ, 0 < n ∧ (cost b S n : ℝ) / n = x} (b : ℝ) := by
  constructor
  · rintro _ ⟨n, hn, rfl⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
    simp [cost]
  · intro y hy
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    have hlo : y ≤ (cost b S (n+1) : ℝ) / (↑(n+1 : ℕ) : ℝ) :=
      hy ⟨n+1, Nat.succ_pos n, rfl⟩
    have hnpos : (0 : ℝ) < ↑(n+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hhi : (cost b S (n+1) : ℝ) / (↑(n+1 : ℕ) : ℝ) ≤
        b + 1 / (↑(n+1 : ℕ) : ℝ) := by
      have he : (indicator S (n+1) : ℝ) ≤ 1 := by exact_mod_cast penalty_le S (n+1)
      rw [cost, Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ hnpos.ne']
      exact add_le_add_left (div_le_div_of_nonneg_right he hnpos.le) _
    exact (not_lt_of_ge (hlo.trans hhi)) (by
      rw [add_comm, ← lt_sub_iff_add_lt]
      simpa using hn)

/-! ## Rational rates with a common denominator -/

variable {a t m : ℕ}

/-- Allow m copies of a rank-x projection. For a comparison block of
rank r and any cap covering the ceiling, this is the exact scalar minimum. -/
theorem ceiling_program (hm : 0 < m) (r : ℕ) {cap : ℕ} (hc : r ≤ m * cap) :
    IsLeast {v : ℕ | ∃ x : ℕ, x ≤ cap ∧ v = x + (r - m*x)} (r ⌈/⌉ m) := by
  constructor
  · refine ⟨_,(ceilDiv_le_iff_le_mul hm).mpr hc,?_⟩
    have h : r ≤ m * (r ⌈/⌉ m) := (ceilDiv_le_iff_le_mul hm).mp le_rfl
    rw [Nat.sub_eq_zero_of_le h, add_zero]
  · rintro _ ⟨x,_,rfl⟩
    apply (ceilDiv_le_iff_le_mul hm).mpr
    rw [mul_add]
    have h := Nat.le_mul_of_pos_left (r - m*x) hm
    omega

/-- Round after adding the penalty. -/
def rounded (a m : ℕ) (S : Set ℕ) (n : ℕ) := (cost a S n) ⌈/⌉ m

def rationalCost (b a m : ℕ) (S : Set ℕ) (n : ℕ) := b * n + rounded a m S n

def Compatible (a m : ℕ) (S : Set ℕ) := ∀ n ∈ S, m ∣ a*n

theorem rounded_le (hm : 0 < m) {S : Set ℕ} {n x : ℕ} :
    rounded a m S n ≤ x ↔ cost a S n ≤ m*x :=
  ceilDiv_le_iff_le_mul hm

theorem rounded_bound (hm : 0 < m) (S : Set ℕ) (n : ℕ) :
    a*n ≤ m * rounded a m S n :=
  (Nat.le_add_right _ _).trans ((rounded_le hm).mp le_rfl)

theorem rounded_subadd (hm : 0 < m) (S : Set ℕ) (h0 : 0 ∈ S)
    (hadd : ∀ i ∈ S, ∀ j ∈ S, i+j ∈ S) :
    Subadd (rounded a m S) := by
  refine ⟨by simp [rounded,cost,indicator_zero.mpr h0], fun i j => (rounded_le hm).mpr ?_⟩
  rw [mul_add]
  have hi := (rounded_le (a:=a) (S:=S) (n:=i) hm).mp le_rfl
  have hj := (rounded_le (a:=a) (S:=S) (n:=j) hm).mp le_rfl
  have h := (indicator_subadd S h0 hadd).2 i j
  rw [cost, mul_add]
  unfold cost at hi hj
  omega

/-- An increase in the numerator absorbs the whole one-unit penalty
before division. At equal numerators the penalty order suffices. -/
theorem rounded_ordered (hm : 0 < m) (S T : Set ℕ)
    (h : a < t ∨ a = t ∧ T ⊆ S) (n : ℕ) (hn : 0 < n) :
    rounded a m S n ≤ rounded t m T n := by
  apply (rounded_le hm).mpr
  apply le_trans _ ((rounded_le hm).mp le_rfl)
  rw [cost,cost]
  have hu := penalty_le S n
  rcases h with ht | ⟨rfl,hs⟩
  · have hp := Nat.mul_lt_mul_of_pos_right ht hn
    omega
  by_cases hT : n ∈ T
  · rw [indicator_zero.mpr (hs hT)]
    omega
  have he := mt indicator_zero.mp hT
  omega

theorem rational_two_costs (b : ℕ) (hm : 0 < m) (S T : Set ℕ)
    (h : a < t ∨ a = t ∧ T ⊆ S) (n : ℕ) (hn : 0 < n) :
    b * n + max (rounded a m S n) (rounded t m T n) = rationalCost b t m T n := by
  rw [max_eq_right (rounded_ordered hm S T h n hn), rationalCost]

/-- The penalty and the rounding error have to vanish simultaneously. -/
theorem rounded_exact (hm : 0 < m) (S : Set ℕ) (n : ℕ) :
    m * rounded a m S n = a*n ↔ n ∈ S ∧ m ∣ a*n := by
  constructor
  · intro h
    have hle := (rounded_le (a:=a) (S:=S) (n:=n) hm).mp le_rfl
    rw [h,cost] at hle
    exact ⟨indicator_zero.mp (by omega),⟨_,h.symm⟩⟩
  · rintro ⟨hS,x,hx⟩
    have hu : rounded a m S n ≤ x := by
      rw [rounded_le hm, cost, indicator_zero.mpr hS, add_zero, hx]
    exact le_antisymm ((Nat.mul_le_mul_left m hu).trans_eq hx.symm) (rounded_bound hm S n)

private theorem ratio_form (b a m : ℕ) (S : Set ℕ) {n : ℕ} (hn : 0 < n) :
    (rationalCost b a m S n : ℝ) / n = b + (rounded a m S n : ℝ) / n := by
  rw [rationalCost, Nat.cast_add, Nat.cast_mul, add_div,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem rational_attains_iff (b : ℕ) (hm : 0 < m) (S : Set ℕ) (n : ℕ) (hn : 0 < n) :
    (rationalCost b a m S n : ℝ) / n = b + (a : ℝ) / m ↔ n ∈ S ∧ m ∣ a*n := by
  rw [ratio_form _ _ _ _ hn, add_right_inj,
    div_eq_div_iff (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hm.ne'),
    mul_comm _ (m:ℝ), ← rounded_exact hm S n]
  exact_mod_cast Iff.rfl

/-- A one-unit error suffices even at sizes incompatible with the denominator. -/
theorem rational_bounds (b : ℕ) (hm : 0 < m) (S : Set ℕ) (n : ℕ) (hn : 0 < n) :
    b + (a:ℝ)/m ≤ (rationalCost b a m S n : ℝ) / n ∧
    (rationalCost b a m S n : ℝ) / n ≤ b + (a:ℝ)/m + 1/n := by
  rw [ratio_form _ _ _ _ hn]
  constructor
  · rw [add_le_add_iff_left, div_le_div_iff₀ (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn),
      mul_comm _ (m:ℝ)]
    exact_mod_cast rounded_bound (a:=a) hm S n
  · have hu : rounded a m S n ≤ (a*n)/m+1 := by
      rw [rounded_le hm, cost, mul_add, mul_one]
      have hl := Nat.div_add_mod (a*n) m
      have hr := Nat.mod_lt (a*n) hm
      have he := penalty_le S n
      omega
    rw [add_assoc, add_le_add_iff_left, div_le_iff₀ (Nat.cast_pos.mpr hn),
      add_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), div_mul_eq_mul_div,
      ← Nat.cast_mul]
    have hfloor : ((↑((a*n)/m : ℕ) : ℝ)) ≤ (↑(a*n : ℕ) : ℝ)/m := by
      rw [← Nat.floor_div_eq_div (K:=ℝ)]
      exact Nat.floor_le (by positivity)
    exact (Nat.cast_le.mpr hu).trans (by
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_right hfloor _)

open Filter Topology

theorem rational_limit (b : ℕ) (hm : 0 < m) (S : Set ℕ) :
    Tendsto (fun n : ℕ => (rationalCost b a m S n : ℝ) / n) atTop
      (𝓝 (b + (a:ℝ)/m)) := by
  have h := (eventually_gt_atTop (0:ℕ)).mono
    (fun n hn => rational_bounds (a:=a) b hm S n hn)
  have hc : Tendsto (fun _ : ℕ => b + (a:ℝ)/m) atTop (𝓝 (b + (a:ℝ)/m)) :=
    tendsto_const_nhds
  have hu := hc.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hc hu
    (h.mono fun _ he => he.1) (h.mono fun _ he => he.2)

theorem rational_rate (b : ℕ) (hm : 0 < m) (S : Set ℕ) :
    IsGLB {x : ℝ | ∃ n : ℕ, 0 < n ∧ (rationalCost b a m S n : ℝ) / n = x}
      (b + (a:ℝ)/m) := by
  constructor
  · rintro _ ⟨n,hn,rfl⟩
    exact (rational_bounds b hm S n hn).1
  · intro y hy
    exact ge_of_tendsto (rational_limit b hm S)
      ((eventually_gt_atTop (0:ℕ)).mono fun n hn => hy ⟨n,hn,rfl⟩)

/-- Integrality on S converts the ceiling into the stated floor formula. -/
theorem rounded_floor (hm : 0 < m) {S : Set ℕ} (hS : Compatible a m S) (n : ℕ) :
    rounded a m S n = ⌊(a:ℝ)/m * n⌋₊ + indicator S n := by
  rw [div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_eq_div]
  by_cases hn : n ∈ S
  · rw [indicator_zero.mpr hn, add_zero]
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [Nat.mul_div_cancel' (hS n hn)]
    exact (rounded_exact hm S n).mpr ⟨hn,hS n hn⟩
  · have hi : indicator S n = 1 := by
      have hu := penalty_le S n
      have he := mt indicator_zero.mp hn
      omega
    rw [rounded, cost, hi, Nat.ceilDiv_eq_add_pred_div,
      Nat.add_right_comm (a*n) 1 m, Nat.add_sub_cancel, Nat.add_div_right _ hm]

theorem floor_formula (b : ℕ) (hm : 0 < m) {S : Set ℕ} (hS : Compatible a m S) (n : ℕ) :
    rationalCost b a m S n = b*n + ⌊(a:ℝ)/m * n⌋₊ + indicator S n := by
  rw [rationalCost, rounded_floor hm hS, ← add_assoc]

/-- A rate and all its positive attaining sizes, for a numerical profile. -/
def HasSizes (f : ℕ → ℕ) (v : ℝ) (S : Set ℕ) : Prop :=
  IsGLB {x : ℝ | ∃ n : ℕ, 0 < n ∧ (f n : ℝ) / n = x} v ∧
  ∀ n : ℕ, 0 < n → ((f n : ℝ) / n = v ↔ n ∈ S)

theorem rational_sizes (b : ℕ) (hm : 0 < m) {S : Set ℕ} (hS : Compatible a m S) :
    HasSizes (rationalCost b a m S) (b + (a:ℝ)/m) S := by
  refine ⟨rational_rate b hm S, fun n hn => ?_⟩
  rw [rational_attains_iff b hm S n hn]
  exact and_iff_left_of_imp (hS n)

theorem HasSizes.compatible {f : ℕ → ℕ} {b : ℕ} (hm : 0 < m) {S : Set ℕ}
    (h : HasSizes f (b + (a:ℝ)/m) S) : Compatible a m S := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · simp
  have he := (h.2 n hp).mpr hn
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hp.ne'), add_mul, div_mul_eq_mul_div] at he
  have he' := congrArg (fun x : ℝ => x * m) he
  dsimp only at he'
  rw [add_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')] at he'
  have hnat : f n * m = b*n*m + a*n := by exact_mod_cast he'
  exact (Nat.dvd_add_right (dvd_mul_left m (b*n))).mp
    (hnat ▸ (dvd_mul_left m (f n)))

/-- Necessity uses only integrality, the order of the two profiles,
and the convention that zero belongs to the first set. -/
theorem necessary {b : ℕ} (hm : 0 < m) {S T : Set ℕ} (h0 : 0 ∈ S)
    {f g : ℕ → ℕ} (hfg : ∀ n, 0 < n → f n ≤ g n)
    (hf : HasSizes f (b + (a:ℝ)/m) S) (hg : HasSizes g (b + (t:ℝ)/m) T) :
    Compatible a m S ∧ Compatible t m T ∧ (a < t ∨ a = t ∧ T ⊆ S) := by
  have hl (n : ℕ) (hn : 0 < n) :
      b + (a:ℝ)/m ≤ (f n:ℝ) / n := hf.1.1 ⟨n,hn,rfl⟩
  have hu (n : ℕ) (hn : 0 < n) :
      (f n:ℝ)/n ≤ (g n:ℝ)/n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hfg n hn)) (Nat.cast_nonneg _)
  have he : b + (a:ℝ)/m ≤ b + (t:ℝ)/m := by
    apply hg.1.2
    rintro _ ⟨n,hn,rfl⟩
    exact (hl n hn).trans (hu n hn)
  rw [add_le_add_iff_left, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hm)] at he
  have hat : a ≤ t := by exact_mod_cast he
  refine ⟨hf.compatible hm, hg.compatible hm, ?_⟩
  rcases hat.eq_or_lt with rfl | h
  · right
    refine ⟨rfl,fun n hn => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · exact h0
    apply (hf.2 n hp).mp
    exact le_antisymm ((hu n hp).trans_eq ((hg.2 n hp).mpr hn)) (hl n hp)
  exact Or.inl h

/-- Exact conditions on two numerical profiles in the maximum formula.
The graph construction realizing the inputs to this formula is separate. -/
theorem rational_pair_iff (b : ℕ) (hm : 0 < m) (S T : Set ℕ) (h0 : 0 ∈ S) :
    ((∀ n, 0 < n → b*n + max (rounded a m S n) (rounded t m T n) =
        rationalCost b t m T n) ∧
      HasSizes (rationalCost b a m S) (b + (a:ℝ)/m) S ∧
      HasSizes (rationalCost b t m T) (b + (t:ℝ)/m) T) ↔
      Compatible a m S ∧ Compatible t m T ∧ (a < t ∨ a = t ∧ T ⊆ S) := by
  constructor
  · rintro ⟨h,hS,hT⟩
    refine necessary hm h0 (fun n hn => ?_) hS hT
    rw [← h n hn, rationalCost]
    exact Nat.add_le_add_left (le_max_left _ _) _
  · rintro ⟨hS,hT,h⟩
    exact ⟨rational_two_costs b hm S T h, rational_sizes b hm hS, rational_sizes b hm hT⟩

end
end AttainmentPair
