import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.List.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-!
# Realizing disagreement bounds by paths of exclusion constraints

The first part proves the finite version with integer capacities.
In a uniform sample of size `2n`, an event of size `n` is a fair bit.
A step of capacity `k` inserts a vertex of demand `n - k` between
two fair bits. Its event must avoid both endpoint events. The path
theorem constructs every intermediate event on the original sample.

The second part works with arbitrary probability measures and real
capacities. A single independent uniform coordinate realizes every
path simultaneously. The graph theorem allows lower bounds at every
vertex and uses a private neighbour to force each endpoint to be fair.
-/

namespace DistancePath
open Finset
open scoped symmDiff

variable {α : Type*} [DecidableEq α] {U X Y Z : Finset α}

/-- Events on the fixed sample space with probability one half. -/
def Fair (U X : Finset α) : Prop := X ⊆ U ∧ 2 * #X = #U

/-- The intervening vertex has a lower bound on its size. The parameter
`b` is the allowed number of disagreements, before division by `#U`. -/
def Bridge (U : Finset α) (b : ℕ) (X Y : Finset α) : Prop :=
  ∃ M ⊆ U, Disjoint M X ∧ Disjoint M Y ∧ #U ≤ 2 * #M + b

theorem double_diff (h : #X = #Y) : #(X ∆ Y) = 2 * #(X \ Y) := by
  change #((X \ Y) ∪ (Y \ X)) = _
  have hd : Disjoint (X \ Y) (Y \ X) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  rw [card_union_of_disjoint hd, ← card_sdiff_comm h, Nat.two_mul]

/-- Exact size of the largest event avoiding both endpoints. -/
theorem available (hx : Fair U X) (hy : Fair U Y) :
    2 * #(U \ (X ∪ Y)) + #(X ∆ Y) = #U := by
  have hu := card_sdiff_add_card_eq_card (union_subset hx.1 hy.1)
  have hv := card_sdiff_add_card X Y
  have hxy : #X = #Y := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hx.2.trans hy.2.symm)
  rw [double_diff hxy]
  have := hy.2
  omega

theorem bridge_iff (hx : Fair U X) (hy : Fair U Y) (b : ℕ) :
    Bridge U b X Y ↔ #(X ∆ Y) ≤ b := by
  have h := available hx hy
  constructor
  · rintro ⟨M, hm, hmx, hmy, hsize⟩
    have hsub : M ⊆ U \ (X ∪ Y) := by
      intro a ha
      exact mem_sdiff.mpr ⟨hm ha,
        disjoint_left.mp (disjoint_union_right.mpr ⟨hmx, hmy⟩) ha⟩
    have := card_le_card hsub
    omega
  · intro hb
    have hd : Disjoint (U \ (X ∪ Y)) (X ∪ Y) := sdiff_disjoint
    exact ⟨_, sdiff_subset, (disjoint_union_right.mp hd).1,
      (disjoint_union_right.mp hd).2, by omega⟩

/-- Move exactly `k` pairs of atoms towards the target, preserving fairness. -/
theorem split (hx : Fair U X) (hy : Fair U Y)
    (k : ℕ) (hk : 2 * k ≤ #(X ∆ Y)) :
    ∃ Z, Fair U Z ∧ #(X ∆ Z) = 2 * k ∧ #(Z ∆ Y) + 2 * k = #(X ∆ Y) := by
  have hxy : #X = #Y := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hx.2.trans hy.2.symm)
  have he := double_diff hxy
  have hf := card_sdiff_comm hxy
  obtain ⟨R, hr, hrc⟩ := exists_subset_card_eq (show k ≤ #(X \ Y) by omega)
  obtain ⟨S, hs, hsc⟩ := exists_subset_card_eq (show k ≤ #(Y \ X) by omega)
  have hrx : R ⊆ X := hr.trans sdiff_subset
  have hsy : S ⊆ Y := hs.trans sdiff_subset
  let Z := (X \ R) ∪ S
  have hz : #Z = #X := by
    have hd : Disjoint (X \ R) S := by
      exact disjoint_left.mpr fun _ ha hb =>
        (mem_sdiff.mp (hs hb)).2 (mem_sdiff.mp ha).1
    have hp := card_sdiff_add_card_eq_card hrx
    unfold Z
    rw [card_union_of_disjoint hd]
    omega
  have hzu : Z ⊆ U := union_subset (sdiff_subset.trans hx.1) (hsy.trans hy.1)
  have hfirst : X \ Z = R := by
    ext a
    simp only [Z, mem_sdiff, mem_union]
    constructor
    · intro ha
      by_contra h
      exact ha.2 (.inl ⟨ha.1, h⟩)
    · intro ha
      exact ⟨hrx ha, fun h => h.elim (fun v => v.2 ha)
        (fun v => (mem_sdiff.mp (hr ha)).2 (hsy v))⟩
  have hlast : Z \ Y = (X \ Y) \ R := by
    ext a
    simp only [Z, mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact ⟨⟨h.1, hn⟩, h.2⟩
      · exact (hn (hsy h)).elim
    · exact fun h => ⟨.inl ⟨h.1.1, h.2⟩, h.1.2⟩
  refine ⟨Z, ⟨hzu, by rw [hz, hx.2]⟩, ?_, ?_⟩
  · rw [double_diff hz.symm, hfirst, hrc]
  · rw [double_diff (hz.trans hxy), hlast]
    have := card_sdiff_add_card_eq_card hr
    omega

/-- A chain with one prescribed capacity per step, and fair interior bits. -/
def Chain (U : Finset α) (step : ℕ → Finset α → Finset α → Prop) :
    List ℕ → Finset α → Finset α → Prop
  | [], X, Y => X = Y
  | k :: ks, X, Y => ∃ Z, Fair U Z ∧ step k X Z ∧ Chain U step ks Z Y

theorem triangle (X Z Y : Finset α) :
    #(X ∆ Y) ≤ #(X ∆ Z) + #(Z ∆ Y) := by
  have h : X ∆ Y ⊆ (X ∆ Z) ∪ (Z ∆ Y) := by
    intro a ha
    simp only [mem_union, mem_symmDiff] at ha ⊢
    rcases ha with h | h <;> by_cases hz : a ∈ Z
    · exact .inr (.inl ⟨hz, h.2⟩)
    · exact .inl (.inl ⟨h.1, hz⟩)
    · exact .inl (.inr ⟨hz, h.2⟩)
    · exact .inr (.inr ⟨h.1, hz⟩)
  exact (card_le_card h).trans (card_union_le _ _)

theorem chain_iff (step : ℕ → Finset α → Finset α → Prop)
    (hstep : ∀ k A B, Fair U A → Fair U B → (step k A B ↔ #(A ∆ B) ≤ 2 * k))
    (hx : Fair U X) (hy : Fair U Y) (ks : List ℕ) :
    Chain U step ks X Y ↔ #(X ∆ Y) ≤ 2 * ks.sum := by
  induction ks generalizing X with
  | nil => simp [Chain, symmDiff_eq_empty]
  | cons k ks ih =>
    rw [Chain, List.sum_cons]
    constructor
    · rintro ⟨Z, hz, h1, h2⟩
      have hs := (hstep k X Z hx hz).mp h1
      have ht := (ih hz).mp h2
      have := triangle X Z Y
      omega
    · intro h
      by_cases hk : 2 * k ≤ #(X ∆ Y)
      · obtain ⟨Z, hz, h1, h2⟩ := split hx hy k hk
        exact ⟨Z, hz, (hstep k X Z hx hz).mpr h1.le, (ih hz).mpr (by omega)⟩
      · exact ⟨Y, hy, (hstep k X Y hx hy).mpr (by omega), (ih hy).mpr (by simp)⟩

theorem distance_chain_iff (hx : Fair U X) (hy : Fair U Y) (ks : List ℕ) :
    Chain U (fun k A B => #(A ∆ B) ≤ 2 * k) ks X Y ↔ #(X ∆ Y) ≤ 2 * ks.sum :=
  chain_iff _ (fun _ _ _ _ _ => Iff.rfl) hx hy ks

/-- A path alternating fair vertices and intervening vertices with the given
demands realizes exactly the sum of the allowed disagreement counts. -/
theorem bridge_chain_iff (hx : Fair U X) (hy : Fair U Y) (ks : List ℕ) :
    Chain U (fun k => Bridge U (2 * k)) ks X Y ↔ #(X ∆ Y) ≤ 2 * ks.sum :=
  chain_iff _ (fun k _ _ ha hb => bridge_iff ha hb (2 * k)) hx hy ks


end DistancePath

namespace DistancePath.Probability
open MeasureTheory Set
open scoped symmDiff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Set Ω}

def Fair (μ : Measure Ω) (X : Set Ω) : Prop :=
  MeasurableSet X ∧ μ.real X = 1 / 2

/-- A single intervening vertex, adjacent to both endpoints. -/
def Bridge (μ : Measure Ω) (c : ℝ) (X Y : Set Ω) : Prop :=
  ∃ M, MeasurableSet M ∧ Disjoint M X ∧ Disjoint M Y ∧ (1 - c) / 2 ≤ μ.real M

/-- Lower bounds alone suffice at the nominally fair internal vertices. -/
def HalfDemand (μ : Measure Ω) (X : Set Ω) : Prop :=
  MeasurableSet X ∧ 1 / 2 ≤ μ.real X

omit [IsProbabilityMeasure μ] in
theorem Fair.demand (h : Fair μ X) : HalfDemand μ X := ⟨h.1, h.2.ge⟩

/-- A private neighbour with the same lower bound forces exact fairness. -/
theorem fair_iff_partner :
    Fair μ X ↔ HalfDemand μ X ∧ ∃ Z, HalfDemand μ Z ∧ Disjoint X Z := by
  have hu : μ.real univ = 1 := by simp [measureReal_def]
  constructor
  · intro hx
    have hadd := measureReal_add_measureReal_compl (μ := μ) hx.1
    refine ⟨hx.demand, Xᶜ, ⟨hx.1.compl, ?_⟩, disjoint_compl_right⟩
    linarith [hx.2]
  · rintro ⟨hx, Z, hz, hdis⟩
    have hadd := measureReal_union (μ := μ) hdis hz.1
    have hm := measureReal_mono (μ := μ) (Set.subset_univ (X ∪ Z))
    exact ⟨hx.1, by linarith [hx.2, hz.2]⟩

/-- The correction for endpoint masses above or below one half. -/
theorem available_mass (hx : MeasurableSet X) (hy : MeasurableSet Y) :
    μ.real (X ∪ Y)ᶜ = 1 - (μ.real (X ∆ Y) + μ.real X + μ.real Y) / 2 := by
  have hadd := measureReal_add_measureReal_compl (μ := μ) (hx.union hy)
  have hu : μ.real univ = 1 := by simp [measureReal_def]
  rw [measureReal_symmDiff_eq hx hy, measureReal_diff' hy, measureReal_diff' hx,
    Set.union_comm Y X]
  linarith

theorem available (hx : Fair μ X) (hy : Fair μ Y) :
    μ.real (X ∪ Y)ᶜ = (1 - μ.real (X ∆ Y)) / 2 := by
  rw [available_mass hx.1 hy.1, hx.2, hy.2]
  ring

theorem bridge_iff_total (hx : MeasurableSet X) (hy : MeasurableSet Y) (c : ℝ) :
    Bridge μ c X Y ↔ μ.real (X ∆ Y) + μ.real X + μ.real Y ≤ 1 + c := by
  have hav := available_mass (μ := μ) hx hy
  constructor
  · rintro ⟨M, _, hmx, hmy, hsize⟩
    have hm : M ⊆ (X ∪ Y)ᶜ := subset_compl_iff_disjoint_right.mpr
      (Set.disjoint_union_right.mpr ⟨hmx, hmy⟩)
    have := measureReal_mono (μ := μ) hm
    linarith
  · intro hb
    have hd : Disjoint (X ∪ Y)ᶜ (X ∪ Y) := subset_compl_iff_disjoint_right.mp subset_rfl
    exact ⟨_, (hx.union hy).compl, (Set.disjoint_union_right.mp hd).1,
      (Set.disjoint_union_right.mp hd).2, by linarith⟩

theorem bridge_bound (hx : HalfDemand μ X) (hy : HalfDemand μ Y) {c : ℝ}
    (h : Bridge μ c X Y) : μ.real (X ∆ Y) ≤ c := by
  linarith [hx.2, hy.2, (bridge_iff_total hx.1 hy.1 c).mp h]

/-- The exact probability criterion for a single intervening vertex. -/
theorem bridge_iff (hx : Fair μ X) (hy : Fair μ Y) (c : ℝ) :
    Bridge μ c X Y ↔ μ.real (X ∆ Y) ≤ c := by
  rw [bridge_iff_total hx.1 hy.1 c, hx.2, hy.2]
  constructor <;> intro h <;> linarith


noncomputable section

/-- Law of the one independent uniform variable used by the whole path. -/
def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure uniform where
  measure_univ := by simp [uniform, Real.volume_Ioc]

theorem interval {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    uniform.real (Ioc s t) = t - s := by
  rw [uniform, measureReal_restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc hs ht), Real.volume_real_Ioc_of_le hst]

/-- Switch from the first event to the second at a uniform time. -/
def mix (X Y : Set Ω) (t : ℝ) : Set (Ω × ℝ) :=
  (X ×ˢ Ioc t 1) ∪ (Y ×ˢ Ioc 0 t)

omit [MeasurableSpace Ω] in
@[simp] theorem mix_zero (X Y : Set Ω) : mix X Y 0 = X ×ˢ Ioc 0 (1 : ℝ) := by
  simp [mix]

omit [MeasurableSpace Ω] in
@[simp] theorem mix_one (X Y : Set Ω) : mix X Y 1 = Y ×ˢ Ioc 0 (1 : ℝ) := by
  simp [mix]

theorem fair_mix (hx : Fair μ X) (hy : Fair μ Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Fair (μ.prod uniform) (mix X Y t) := by
  have hd : Disjoint (X ×ˢ Ioc t 1) (Y ×ˢ Ioc 0 t) :=
    Set.disjoint_prod.mpr (.inr (Set.disjoint_left.mpr fun _ h k => h.1.not_ge k.2))
  have hy' := hy.1.prod (measurableSet_Ioc (a := (0 : ℝ)) (b := t))
  refine ⟨(hx.1.prod measurableSet_Ioc).union hy', ?_⟩
  rw [mix, measureReal_union hd hy', measureReal_prod_prod, measureReal_prod_prod,
    interval ht.1 ht.2 le_rfl, interval le_rfl ht.1 ht.2, hx.2, hy.2]
  ring

omit [MeasurableSpace Ω] in
theorem mix_diff (X Y : Set Ω) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (mix X Y s ∆ mix X Y t) = (X ∆ Y) ×ˢ Ioc s t := by
  ext ⟨x, u⟩
  simp only [mix, Set.mem_symmDiff, Set.mem_union, Set.mem_prod, Set.mem_Ioc]
  by_cases hu : u ≤ s
  · have hu' := hu.trans hst
    simp [hu, hu', not_lt.mpr hu, not_lt.mpr hu']
  have hsu : s < u := lt_of_not_ge hu
  have h0 := hs.trans_lt hsu
  by_cases hu' : u ≤ t
  · have h1 := hu'.trans ht
    simp [hu, hu', hsu, h0, h1, not_lt.mpr hu']
  · have htu : t < u := lt_of_not_ge hu'
    simp [hu, hu', hsu, htu]

theorem mix_distance (μ : Measure Ω) (X Y : Set Ω) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (μ.prod uniform).real (mix X Y s ∆ mix X Y t) = μ.real (X ∆ Y) * (t - s) := by
  rw [mix_diff X Y hs hst ht, measureReal_prod_prod, interval hs hst ht]


/-- A nonempty path of bridges. `last` is the final disagreement bound. -/
def Chain (μ : Measure Ω) (last : ℝ) : List ℝ → Set Ω → Set Ω → Prop
  | [], X, Y => Bridge μ last X Y
  | c :: cs, X, Y => ∃ Z, HalfDemand μ Z ∧ Bridge μ c X Z ∧ Chain μ last cs Z Y

/-- Necessity holds even on the original space, without any randomization. -/
theorem chain_bound (hx : HalfDemand μ X) (hy : HalfDemand μ Y) {last : ℝ} {cs : List ℝ}
    (h : Chain μ last cs X Y) : μ.real (X ∆ Y) ≤ cs.sum + last := by
  induction cs generalizing X with
  | nil =>
    rw [List.sum_nil, zero_add]
    exact bridge_bound hx hy h
  | cons c cs ih =>
    rw [Chain] at h
    obtain ⟨Z, hz, h1, h2⟩ := h
    rw [List.sum_cons, add_assoc]
    exact (measureReal_symmDiff_le (μ := μ) (s := X) (t := Z) Y).trans
      (add_le_add (bridge_bound hx hz h1) (ih hz h2))

private theorem next_time {d s c r : ℝ} (hd : 0 ≤ d) (hs : s ≤ 1) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (h : d * (1 - s) ≤ c + r) :
    ∃ t, s ≤ t ∧ t ≤ 1 ∧ d * (t - s) ≤ c ∧ d * (1 - t) ≤ r := by
  by_cases hc' : d * (1 - s) ≤ c
  · exact ⟨1, hs, le_rfl, hc', by simpa using hr⟩
  have hp : 0 < d := by
    apply lt_of_le_of_ne hd
    intro e
    rw [← e, zero_mul] at hc'
    exact hc' hc
  have ha : c / d ≤ 1 - s := by
    rw [div_le_iff₀ hp, mul_comm]
    exact (lt_of_not_ge hc').le
  refine ⟨s + c / d, le_add_of_nonneg_right (div_nonneg hc hd),
    le_sub_iff_add_le'.mp ha, ?_, ?_⟩
  · rw [add_sub_cancel_left, mul_div_cancel₀ c hp.ne']
  · rw [← sub_sub, mul_sub d (1 - s), mul_div_cancel₀ c hp.ne']
    linarith

theorem mix_chain (hx : Fair μ X) (hy : Fair μ Y) {last : ℝ} (hl : 0 ≤ last)
    {cs : List ℝ} (hc : ∀ c ∈ cs, 0 ≤ c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : μ.real (X ∆ Y) * (1 - s) ≤ cs.sum + last) :
    Chain (μ.prod uniform) last cs (mix X Y s) (mix X Y 1) := by
  induction cs generalizing s with
  | nil =>
    apply (bridge_iff (fair_mix hx hy hs)
      (fair_mix hx hy (Set.right_mem_Icc.mpr zero_le_one)) last).mpr
    rw [mix_distance μ X Y hs.1 hs.2 le_rfl]
    simpa using h
  | cons c cs ih =>
    have htail : ∀ b ∈ cs, 0 ≤ b := fun b hb => hc _ (List.mem_cons_of_mem _ hb)
    rw [List.sum_cons, add_assoc] at h
    obtain ⟨t, hst, ht, h1, h2⟩ := next_time measureReal_nonneg hs.2
      (hc _ List.mem_cons_self) (add_nonneg (List.sum_nonneg htail) hl) h
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hst, ht⟩
    rw [Chain]
    refine ⟨_, (fair_mix hx hy ht').demand, ?_, ih htail ht' h2⟩
    apply (bridge_iff (fair_mix hx hy hs) (fair_mix hx hy ht') c).mpr
    rw [mix_distance μ X Y hs.1 hst ht]
    exact h1

/-- Every nonempty list of nonnegative real capacities is sharp.
One shared independent uniform variable suffices, even if the original
probability space has atoms. Both prescribed endpoint events are preserved. -/
theorem bridge_chain_iff (hx : Fair μ X) (hy : Fair μ Y) {last : ℝ} (hl : 0 ≤ last)
    {cs : List ℝ} (hc : ∀ c ∈ cs, 0 ≤ c) :
    Chain (μ.prod uniform) last cs (X ×ˢ Ioc 0 1) (Y ×ˢ Ioc 0 1) ↔
      μ.real (X ∆ Y) ≤ cs.sum + last := by
  rw [← mix_zero X Y, ← mix_one X Y]
  constructor
  · intro h
    have h' := chain_bound (fair_mix hx hy (Set.left_mem_Icc.mpr zero_le_one)).demand
      (fair_mix hx hy (Set.right_mem_Icc.mpr zero_le_one)).demand h
    rw [mix_distance μ X Y le_rfl zero_le_one le_rfl, sub_zero, mul_one] at h'
    exact h'
  · intro h
    apply mix_chain hx hy hl hc (Set.left_mem_Icc.mpr zero_le_one)
    simpa using h


/-- A graph with vertex set `V` and edge set `E`. Each original vertex has
a private neighbour. Each edge is replaced by its own chain of bridges.
All of the constraints are lower bounds and disjointness conditions on
one and the same probability space. -/
def GraphDemands {V E : Type*} (μ : Measure Ω) (X : V → Set Ω)
    (src dst : E → V) (caps : E → List ℝ) (last : E → ℝ) : Prop :=
  (∀ v, HalfDemand μ (X v) ∧ ∃ Z, HalfDemand μ Z ∧ Disjoint (X v) Z) ∧
  (∀ e, Chain μ (last e) (caps e) (X (src e)) (X (dst e)))

/-- Necessity needs no auxiliary randomness. -/
theorem graph_bound {V E : Type*} {A : V → Set Ω} {src dst : E → V}
    {caps : E → List ℝ} {last : E → ℝ} (h : GraphDemands μ A src dst caps last) :
    (∀ v, Fair μ (A v)) ∧
    (∀ e, μ.real (A (src e) ∆ A (dst e)) ≤ (caps e).sum + last e) :=
  ⟨fun v => fair_iff_partner.mpr (h.1 v),
    fun e => chain_bound (h.1 _).1 (h.1 _).1 (h.2 e)⟩

/-- A single uniform coordinate works simultaneously for all edges,
including edges sharing endpoints. The prescribed vertex events keep
their entire joint distribution under the product extension. -/
theorem graph_iff {V E : Type*} {A : V → Set Ω} (ha : ∀ v, MeasurableSet (A v))
    (src dst : E → V) (caps : E → List ℝ) (last : E → ℝ)
    (hl : ∀ e, 0 ≤ last e) (hc : ∀ e, ∀ c ∈ caps e, 0 ≤ c) :
    GraphDemands (μ.prod uniform) (fun v => A v ×ˢ Ioc 0 1) src dst caps last ↔
    (∀ v, Fair μ (A v)) ∧
    (∀ e, μ.real (A (src e) ∆ A (dst e)) ≤ (caps e).sum + last e) := by
  have liftFair (v : V) : Fair (μ.prod uniform) (A v ×ˢ Ioc 0 1) ↔ Fair μ (A v) := by
    unfold Fair
    rw [measureReal_prod_prod, interval le_rfl zero_le_one le_rfl, sub_zero, mul_one]
    exact ⟨fun h => ⟨ha v, h.2⟩, fun h => ⟨(ha v).prod measurableSet_Ioc, h.2⟩⟩
  constructor
  · intro h
    have hv := fun v => (liftFair v).mp (fair_iff_partner.mpr (h.1 v))
    exact ⟨hv, fun e => (bridge_chain_iff (hv _) (hv _) (hl e) (hc e)).mp (h.2 e)⟩
  · rintro ⟨hv, he⟩
    exact ⟨fun v => fair_iff_partner.mp ((liftFair v).mpr (hv v)),
      fun e => (bridge_chain_iff (hv _) (hv _) (hl e) (hc e)).mpr (he e)⟩


end
end DistancePath.Probability
