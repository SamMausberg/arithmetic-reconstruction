import Arithmetic.Foundations.Completion.Transport20

/-!
# From tensor contractions to compatible lines

Represent a tensor on finitely many planes by a finite sum of pure tensors
with coefficients c. A matrix A from leg i to leg j is a transfer when
contraction against det(Au,v) on that pair is zero. Test the remaining
legs against arbitrary area pairings. The determinant identity below
composes transfers through any third leg. If the transfer space on each
pair has dimension at most one, every closed walk has scalar product.
Transport20 then supplies compatible lines over the original field.
-/

namespace Exterior20
open Matrix Finset Module Transport20

variable {K I T : Type*} [Field K]

/-- The tensor identity with the middle leg tested against z. -/
theorem transfer_identity (A B : Mat K) (u v w z : Plane K) :
    wedge ((B * A) *ᵥ u) w * wedge v z =
      wedge (B *ᵥ v) w * wedge u (A.adjugate *ᵥ z) +
      wedge (A *ᵥ u) v * wedge w (B *ᵥ z) := by
  rw [← mulVec_mulVec, ← wedge_adjugate]
  simp [wedge, mulVec, dotProduct, Fin.sum_univ_two]
  ring

variable [DecidableEq I] [Fintype I] [Fintype T]

def others (i j : I) : Finset I := (univ.erase i).erase j

def probe (x y : I → Plane K) (s : Finset I) : K :=
  ∏ a ∈ s, wedge (x a) (y a)

def transfer (c : T → K) (x : T → I → Plane K) (i j : I) (A : Mat K) : Prop :=
  i ≠ j ∧ ∀ y : I → Plane K,
    ∑ t, c t * wedge (A *ᵥ x t i) (x t j) * probe (x t) y (others i j) = 0

variable {c : T → K} {x : T → I → Plane K}
  {i j k : I} {A B : Mat K}

omit [Fintype I] in
/-- Isolate any chosen leg in a product of probes. -/
theorem probe_factor (x y : I → Plane K) {s : Finset I} (hi : i ∈ s) :
    probe x y s = wedge (x i) (y i) * probe x y (s.erase i) :=
  (mul_prod_erase s (fun a => wedge (x a) (y a)) hi).symm

omit [Fintype I] in
theorem probe_update (x y : I → Plane K) (z : Plane K)
    {s : Finset I} (hi : i ∈ s) :
    probe x (Function.update y i z) s = wedge (x i) z * probe x y (s.erase i) := by
  rw [probe_factor _ _ hi, Function.update_self]
  congr 1
  apply prod_congr rfl
  intro a ha
  rw [Function.update_of_ne (mem_erase.mp ha).1]

theorem transfer.reverse (h : transfer c x i j A) : transfer c x j i A.adjugate := by
  refine ⟨h.1.symm, fun y => ?_⟩
  have he : others j i = others i j := Finset.erase_right_comm
  have hz := congrArg Neg.neg (h.2 y)
  rw [neg_zero, ← sum_neg_distrib] at hz
  rw [← hz]
  apply sum_congr rfl
  intro t _
  rw [he, wedge_swap (A.adjugate *ᵥ _) _, ← wedge_adjugate A, mul_neg, neg_mul]

theorem transfer.scale (h : transfer c x i j A) (a : K) :
    transfer c x i j (a • A) := by
  refine ⟨h.1, fun y => ?_⟩
  have hz := congrArg (fun b : K => a * b) (h.2 y)
  dsimp only at hz
  rw [mul_zero, mul_sum] at hz
  rw [← hz]
  apply sum_congr rfl
  intro t _
  rw [smul_mulVec, wedge_swap (a • _) _, wedge_smul, wedge_swap (x t j)]
  ring

/-- Close the pair equations under composition, including singular maps. -/
theorem transfer.comp (ha : transfer c x i j A) (hb : transfer c x j k B)
    (hik : i ≠ k) : transfer c x i k (B * A) := by
  refine ⟨hik, fun y => ?_⟩
  have hij := ha.1
  have hjk := hb.1
  have hi : i ∈ others j k := by simp [others, hij, hik]
  have hj : j ∈ others i k := by simp [others, hij.symm, hjk]
  have hk : k ∈ others i j := by simp [others, hik.symm, hjk.symm]
  have eq₁ : (others j k).erase i = (others i k).erase j := by
    ext a
    simp only [others, mem_erase]
    tauto
  have eq₂ : (others i j).erase k = (others i k).erase j := Finset.erase_right_comm
  have h₁ := hb.2 (Function.update y i (A.adjugate *ᵥ y j))
  have h₂ := ha.2 (Function.update y k (B *ᵥ y j))
  have hsum := congrArg₂ (· + ·) h₁ h₂
  dsimp only at hsum
  rw [zero_add, ← sum_add_distrib] at hsum
  rw [← hsum]
  apply sum_congr rfl
  intro t _
  rw [probe_factor _ _ hj, probe_update _ _ _ hi, probe_update _ _ _ hk, eq₁, eq₂]
  rw [mul_assoc (c t), ← mul_assoc (wedge ((B * A) *ᵥ _) _), transfer_identity]
  ring

/-- Flattening on the pair i,j in determinant coordinates. A matrix A
parametrizes the bilinear form det(Au,v). The codomain records its
contraction tested against every pure tensor of the other dual legs. -/
def pairMap (c : T → K) (x : T → I → Plane K) (i j : I) :
    Mat K →ₗ[K] ((I → Plane K) → K) where
  toFun A y := ∑ t, c t * wedge (A *ᵥ x t i) (x t j) * probe (x t) y (others i j)
  map_add' A B := by
    funext y
    rw [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    simp only [add_mulVec, wedge, Pi.add_apply]
    ring
  map_smul' a A := by
    funext y
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro t _
    simp only [smul_mulVec, wedge, Pi.smul_apply, smul_eq_mul]
    ring

def LargePairs (c : T → K) (x : T → I → Plane K) : Prop :=
  ∀ i j, i ≠ j → 3 ≤ finrank K (LinearMap.range (pairMap c x i j))

theorem transfer.mem_ker (h : transfer c x i j A) :
    A ∈ LinearMap.ker (pairMap c x i j) :=
  LinearMap.mem_ker.mpr (funext h.2)

open Submodule

/-- Two parallel transfers must be proportional. -/
theorem proportional (hd : LargePairs c x) (ha : transfer c x i j A)
    (hb : transfer c x i j B) (hne : A ≠ 0) : ∃ a : K, a • A = B := by
  have h₁ := hd i j ha.1
  have h₂ := (pairMap c x i j).finrank_range_add_finrank_ker
  have hdim : finrank K (Mat K) = 4 := by
    rw [finrank_matrix]
    simp
  have incl : (K ∙ A) ≤ LinearMap.ker (pairMap c x i j) :=
    (span_singleton_le_iff_mem _ _).mpr ha.mem_ker
  have he : (K ∙ A) = LinearMap.ker (pairMap c x i j) := by
    apply eq_of_le_of_finrank_eq incl
    apply le_antisymm (finrank_mono incl)
    rw [finrank_span_singleton hne]
    omega
  apply mem_span_singleton.mp
  rw [he]
  exact hb.mem_ker

theorem round_trip (hd : LargePairs c x) (ha : transfer c x i j A)
    (hb : transfer c x j i B) : ∃ a : K, B * A = a • (1 : Mat K) := by
  by_cases h : A = 0
  · exact ⟨0, by simp [h]⟩
  have hrev : A.adjugate ≠ 0 := by
    intro hz
    have hz' := congrArg Matrix.adjugate hz
    rw [adjugate_adjugate', Fintype.card_fin, Nat.sub_self, pow_zero, one_smul,
      adjugate_zero] at hz'
    exact h hz'
  obtain ⟨a, rfl⟩ := proportional hd ha.reverse hb hrev
  exact ⟨a * A.det, by rw [Matrix.smul_mul, adjugate_mul, smul_smul]⟩

/-- Walks between distinct vertices compress to one transfer, while
all closed walks are scalar. This induction permits repeated vertices. -/
theorem compress (hd : LargePairs c x) (p : Walk (transfer c x) i j A) :
    (i = j ∧ ∃ a : K, A = a • (1 : Mat K)) ∨ transfer c x i j A := by
  induction p with
  | nil => exact Or.inl ⟨rfl, 1, by simp⟩
  | @snoc j k P B _ hb ih =>
    rcases ih with ⟨rfl, a, rfl⟩ | hp
    · rw [Matrix.mul_smul, mul_one]
      exact Or.inr (hb.scale a)
    by_cases he : i = k
    · subst k
      exact Or.inl ⟨rfl, round_trip hd hp hb⟩
    exact Or.inr (hp.comp hb he)

/-- A collection of two-leg equations annihilating a tensor with all
pair ranks at least three has a simultaneous choice of lines. -/
theorem compatible (hd : LargePairs c x) :
    ∃ L : I → Submodule K (Plane K), (∀ i, finrank K (L i) = 1) ∧
      ∀ i j A, transfer c x i j A → (L i).map A.mulVecLin ≤ L j := by
  have rev : Reversible (transfer c x) :=
    fun _ _ _ h => ⟨1, one_ne_zero, by rw [one_smul]; exact h.reverse⟩
  apply propagate rev (fun _ => ![1, 0])
  · intro i h
    exact one_ne_zero (congrFun h 0)
  intro i P hp
  obtain ⟨a, rfl⟩ := ((compress hd hp).resolve_right (fun h => h.1 rfl)).2
  rw [smul_mulVec, one_mulVec, wedge_smul]
  simp [wedge]

/-- A nonzero vector on each line gives a pure solution to every
bilinear equation annihilating the original tensor. -/
theorem pure_solution (hd : LargePairs c x) :
    ∃ u : I → Plane K, (∀ i, u i ≠ 0) ∧
      ∀ i j A, transfer c x i j A → wedge (A *ᵥ u i) (u j) = 0 := by
  obtain ⟨L, hdL, hL⟩ := compatible hd
  have gen : ∀ i, ∃ u : Plane K, u ≠ 0 ∧ (K ∙ u) = L i := by
    intro i
    obtain ⟨v, hv, _⟩ := finrank_eq_one_iff'.mp (hdL i)
    have ne : (v : Plane K) ≠ 0 := fun hz => hv (Subtype.ext hz)
    exact ⟨v, ne, eq_of_le_of_finrank_eq
      ((span_singleton_le_iff_mem _ _).mpr v.property)
      ((finrank_span_singleton ne).trans (hdL i).symm)⟩
  choose u hu hgen using gen
  refine ⟨u, hu, fun i j A ha => ?_⟩
  rw [wedge_swap, neg_eq_zero, ← map_line _ _ _ (hu j), hgen, hgen]
  exact hL i j A ha

theorem output_identity (A B : Mat K) (u v : Plane K) :
    wedge ((B.adjugate * A) *ᵥ u) v = wedge (A *ᵥ u) (B *ᵥ v) := by
  rw [← mulVec_mulVec, wedge_swap, ← wedge_adjugate, wedge_swap (B *ᵥ _), neg_neg]

variable {J : Type*}

/-- The chart equations in the factor model. The output set can have
any size, and the blocks of the chart map may be singular. -/
def chart_equations (c : T → K) (x : T → I → Plane K) (M : J → I → Mat K) : Prop :=
  ∀ b i j, i ≠ j → ∀ y : I → Plane K,
    ∑ t, c t * wedge (M b i *ᵥ x t i) (M b j *ᵥ x t j) *
      probe (x t) y (others i j) = 0

/-- Once all the two-leg flattenings have rank at least three, the
exterior chart equations imply actual input and output lines. -/
theorem chart_lines (hd : LargePairs c x) (M : J → I → Mat K)
    (hM : chart_equations c x M) :
    ∃ u : I → Plane K, ∃ v : J → Plane K, (∀ i, u i ≠ 0) ∧ (∀ b, v b ≠ 0) ∧
      ∀ b i, M b i *ᵥ u i ∈ (K ∙ v b) := by
  obtain ⟨u, hu, hsol⟩ := pure_solution hd
  have zero : ∀ b i j, wedge (M b i *ᵥ u i) (M b j *ᵥ u j) = 0 := by
    intro b i j
    by_cases h : i = j
    · subst j
      simp [wedge, mul_comm]
    rw [← output_identity]
    apply hsol
    refine ⟨h, fun y => ?_⟩
    simp_rw [output_identity]
    exact hM b i j h y
  have lines : ∀ b, ∃ v : Plane K, v ≠ 0 ∧ ∀ i, M b i *ᵥ u i ∈ (K ∙ v) := by
    intro b
    by_cases h : ∀ i, M b i *ᵥ u i = 0
    · refine ⟨![1, 0], fun hz => one_ne_zero (congrFun hz 0), ?_⟩
      intro i
      rw [h i]
      exact zero_mem _
    push_neg at h
    obtain ⟨j, hj⟩ := h
    exact ⟨_, hj, fun i => (mem_line hj).mpr (zero b j i)⟩
  choose v hv hv' using lines
  exact ⟨u, v, hu, hv, hv'⟩

def lineSum (u : I → Plane K) : (I → K) →ₗ[K] (I → Plane K) where
  toFun a i := a i • u i
  map_add' a b := by funext i; simp [add_smul]
  map_smul' a b := by funext i; simp [smul_smul]

theorem wedge_zero {u v w : Plane K} (hv : v ∈ (K ∙ u)) (hw : w ∈ (K ∙ u)) :
    wedge v w = 0 := by
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hv
  obtain ⟨b, rfl⟩ := mem_span_singleton.mp hw
  simp only [wedge, Pi.smul_apply, smul_eq_mul]
  ring

/-- In chart coordinates the product of the input lines gives a common
isotropic subspace with one dimension for each input pair. -/
theorem chart_isotropic (hd : LargePairs c x) (M : J → I → Mat K)
    (hM : chart_equations c x M) :
    ∃ U : Submodule K (I → Plane K), finrank K U = Fintype.card I ∧
      ∀ y ∈ U, ∀ z ∈ U,
        (∀ i, wedge (y i) (z i) = 0) ∧
        ∀ b, wedge (∑ i, M b i *ᵥ y i) (∑ i, M b i *ᵥ z i) = 0 := by
  obtain ⟨u, v, hu, _, hlines⟩ := chart_lines hd M hM
  have inj : Function.Injective (lineSum u) := by
    intro a b he
    funext i
    exact smul_left_injective K (hu i) (congrFun he i)
  have out : ∀ a : I → K, ∀ b, (∑ i, M b i *ᵥ lineSum u a i) ∈ (K ∙ v b) := by
    intro a b
    apply Submodule.sum_mem
    intro i _
    change M b i *ᵥ (a i • u i) ∈ (K ∙ v b)
    rw [mulVec_smul]
    exact Submodule.smul_mem _ _ (hlines b i)
  refine ⟨LinearMap.range (lineSum u),
    (LinearMap.finrank_range_of_inj inj).trans (finrank_pi K), ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine ⟨fun i => ?_, fun j => wedge_zero (out a j) (out b j)⟩
  apply wedge_zero (u := u i)
  · exact mem_span_singleton.mpr ⟨a i, rfl⟩
  · exact mem_span_singleton.mpr ⟨b i, rfl⟩

end Exterior20
