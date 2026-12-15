import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod

/-!
# One contract for two questions

The marked prices live on the binary cube. Distinct answers may have
the same centre and different charges. A presentation supplies a larger
set of answers and a simultaneous decoder. Its existence follows from
the geometric argument in the paper and is an input to the transfer
results here. Rigidity enters separately for counting. The verifier
results concern finite sets and functions, without running-time bounds.
-/
namespace Cones18

abbrev Word (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def ham (x y : Word n) : ℕ := ∑ i, if x i = y i then 0 else 1

def misses (a b y : Word n) : ℕ :=
  ∑ i, if a i = b i ∧ y i ≠ a i then 1 else 0

def Between (a b y : Word n) : Prop := ∀ i, a i = b i → y i = a i

@[simp] theorem ham_self (x : Word n) : ham x x = 0 := by simp [ham]

theorem ham_eq_zero (x y : Word n) : ham x y = 0 ↔ x = y := by
  unfold ham
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [funext_iff]

theorem triangle (x y z : Word n) : ham x z ≤ ham x y + ham y z := by
  unfold ham
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  cases x i <;> cases y i <;> cases z i <;> decide

theorem misses_eq_zero (a b y : Word n) : misses a b y = 0 ↔ Between a b y := by
  unfold misses
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [Between]

theorem diagonal (a b y : Word n) :
    ham y a + ham y b = ham a b + 2 * misses a b y := by
  unfold ham misses
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases a i <;> cases b i <;> cases y i <;> decide

section Pair

variable (B : ℕ) (c : Word n → ℕ)

def price (y b : Word n) : ℕ := B + c y + 2 * ham y b

def joint (a b y : Word n) : ℕ := price B c y a + price B c y b

theorem unique_single (hc : ∀ x, c x ≤ 1) (b y : Word n) :
    price B c y b ≤ price B c b b ↔ y = b := by
  constructor
  · intro h
    unfold price at h
    rw [ham_self] at h
    rw [← ham_eq_zero y b]
    have := hc b
    omega
  · rintro rfl
    exact le_rfl

theorem joint_formula (a b y : Word n) :
    joint B c a b y = 2 * B + 2 * ham a b + 2 * c y + 4 * misses a b y := by
  unfold joint price
  have := diagonal a b y
  omega

/-- Full characterization of the minimizers, including ties. -/
theorem pair_iff (hc : ∀ x, c x ≤ 1) (a b y : Word n) :
    (∀ z, joint B c a b y ≤ joint B c a b z) ↔
      Between a b y ∧ ∀ z, Between a b z → c y ≤ c z := by
  simp only [joint_formula, ← misses_eq_zero]
  constructor
  · intro h
    have ha := h a
    have hz := (misses_eq_zero a b a).mpr (fun _ _ => rfl)
    have := hc a
    refine ⟨by omega, fun z hzero => ?_⟩
    have := h z
    omega
  · rintro ⟨hy, h⟩ z
    by_cases hz : misses a b z = 0
    · have := h z hz
      omega
    have := hc y
    omega

/-- The interval minimum is attained. Substitution in the joint formula
gives the attained minimum over all words. -/
theorem pair_minimum (hc : ∀ x, c x ≤ 1) (a b : Word n) :
    ∃ t, IsLeast {k | ∃ y, Between a b y ∧ c y = k} t ∧
      IsLeast (Set.range (joint B c a b)) (2 * B + 2 * ham a b + 2 * t) := by
  obtain ⟨y, _, h⟩ := Finset.exists_min_image Finset.univ (joint B c a b)
    Finset.univ_nonempty
  have best (z) := h z (Finset.mem_univ z)
  obtain ⟨hy, hmin⟩ := (pair_iff B c hc a b y).mp best
  have eq := joint_formula B c a b y
  rw [(misses_eq_zero a b y).mpr hy, Nat.mul_zero, Nat.add_zero] at eq
  refine ⟨c y, ⟨⟨y, hy, rfl⟩, ?_⟩, ⟨y, eq⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hmin z hz
  · rintro _ ⟨z, rfl⟩
    exact eq ▸ best z

end Pair

/-- A finite collection of marked answers, indexed by A. The common
baseline has been removed. A centre need not have a unique witness. -/
structure Catalogue (n : ℕ) (A : Type*) where
  centre : A → Word n
  charge : A → ℕ

namespace Catalogue

variable {A D : Type*} (C : Catalogue n A)

def cost (a : A) (x : Word n) := C.charge a + 2 * ham (C.centre a) x

theorem variation (a : A) (x y : Word n) :
    C.cost a y ≤ C.cost a x + 2 * ham x y := by
  unfold cost
  have := triangle (C.centre a) x y
  omega

@[simp] theorem cost_centre (a : A) : C.cost a (C.centre a) = C.charge a := by
  simp [cost]

/-- Any two settings impose one common residue difference on all
marked prices. No convexity or minimality is used here. -/
theorem residue (a b : Word n) :
    ∃ d : ℕ, (d = 0 ∨ d = 2) ∧ ∀ x, C.cost x b % 4 = (C.cost x a + d) % 4 := by
  refine ⟨2 * (ham a b % 2), by omega, ?_⟩
  intro x
  have := diagonal a b (C.centre x)
  unfold cost
  omega

/-- The first two coordinates of the rows (0,0,1) and (1,0,0)
already force a scale divisible by four whenever both rows occur. -/
theorem scale_dvd (a b : Word n) (x y : A) (B M : ℕ)
    (xa : C.cost x a = B) (xb : C.cost x b = B)
    (ya : C.cost y a = B + M) (yb : C.cost y b = B) : 4 ∣ M := by
  obtain ⟨d, _, h⟩ := C.residue a b
  have hx := h x
  have hy := h y
  omega

variable [Fintype A] [Nonempty A]

def best (x : Word n) := Finset.univ.inf' Finset.univ_nonempty (fun a => C.cost a x)

def cone (x y : Word n) := C.best x + 2 * ham x y

def Below (x y : Word n) : Prop := C.best y = C.cone x y

def Root (x : Word n) : Prop := ∀ y, C.Below y x → y = x

theorem best_le (a : A) (x : Word n) : C.best x ≤ C.cost a x :=
  Finset.inf'_le (fun b => C.cost b x) (Finset.mem_univ a)

theorem attained (x : Word n) : ∃ a, C.cost a x = C.best x := by
  obtain ⟨a, _, e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a => C.cost a x)
  exact ⟨a, e.symm⟩

theorem best_le_cone (x y : Word n) : C.best y ≤ C.cone x y := by
  obtain ⟨a, ha⟩ := C.attained x
  unfold cone
  rw [← ha]
  exact (C.best_le a y).trans (C.variation a x y)

theorem cone_le_cost (a : A) (x : Word n) : C.cone (C.centre a) x ≤ C.cost a x := by
  have h := C.best_le a (C.centre a)
  rw [C.cost_centre] at h
  exact Nat.add_le_add_right h _

/-- Tightness of a marked answer identifies both its charge at its
own centre and the contact of its cone with the optimum. -/
theorem optimal_iff (a : A) (x : Word n) :
    C.cost a x = C.best x ↔ C.charge a = C.best (C.centre a) ∧ C.Below (C.centre a) x := by
  have h := C.best_le_cone (C.centre a) x
  have h' := C.cone_le_cost a x
  unfold Below
  unfold cone at *
  unfold cost at *
  omega

@[simp] theorem cone_self (x : Word n) : C.cone x x = C.best x := by
  simp [cone]

theorem below_refl (x : Word n) : C.Below x x := (C.cone_self x).symm

theorem below_iff (x y : Word n) :
    C.Below x y ↔ ∀ z, C.cone x z ≤ C.cone y z := by
  constructor
  · intro h z
    unfold Below at h
    unfold cone at *
    have := triangle x y z
    omega
  · intro h
    have hy := h y
    rw [C.cone_self] at hy
    exact le_antisymm (C.best_le_cone x y) hy

theorem below_trans {x y z : Word n} (h : C.Below x y) (k : C.Below y z) :
    C.Below x z :=
  (C.below_iff x z).mpr fun b =>
    ((C.below_iff x y).mp h b).trans ((C.below_iff y z).mp k b)

theorem below_eq {x y : Word n} (h : C.Below x y) (k : C.best y ≤ C.best x) :
    x = y := by
  unfold Below cone at h
  rw [← ham_eq_zero x y]
  omega

theorem below_antisymm {x y : Word n} (h : C.Below x y) (k : C.Below y x) :
    x = y := by
  apply C.below_eq h
  unfold Below cone at k
  omega

/-- Choose a word of least optimum among the words whose cones
touch at x. It is a root, and its cone dominates the cone at x. -/
theorem root_below (x : Word n) : ∃ y, C.Root y ∧ C.Below y x := by
  classical
  let S := Finset.univ.filter (fun y => C.Below y x)
  have mem (z) : z ∈ S ↔ C.Below z x := by simp [S]
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image S C.best ⟨x, (mem x).mpr (C.below_refl x)⟩
  have h := (mem y).mp hy
  refine ⟨y, ?_, h⟩
  intro z hz
  exact C.below_eq hz (hmin z ((mem z).mpr (C.below_trans hz h)))

/-- At a root the optimal answers are exactly copies of the root cone. -/
theorem root_optimal {x : Word n} (hx : C.Root x) (a : A) :
    C.cost a x = C.best x ↔ C.centre a = x ∧ ∀ b, C.cost a b = C.cone x b := by
  constructor
  · intro h
    obtain ⟨ha, k⟩ := (C.optimal_iff a x).mp h
    have e := hx _ k
    refine ⟨e, fun b => ?_⟩
    simp only [cost, cone, ha, e]
  · rintro ⟨_, h⟩
    exact (h x).trans (C.cone_self x)

/-- A simultaneous improvement to a chosen optimum at each root.
The range has exactly one copy per root. -/
theorem root_retraction (rep : Word n → A) (opt : ∀ x, C.cost (rep x) x = C.best x) :
    ∃ T : A → A, (∀ a b, C.cost (T a) b ≤ C.cost a b) ∧
      (∀ x, C.Root x → T (rep x) = rep x) ∧
      (∀ a, ∃ x, C.Root x ∧ T a = rep x) := by
  choose root hr ht using C.root_below
  refine ⟨fun a => rep (root (C.centre a)), ?_, ?_, ?_⟩
  · intro a b
    have h := ((C.root_optimal (hr (C.centre a)) _).mp (opt _)).2 b
    exact h.le.trans (((C.below_iff _ _).mp (ht (C.centre a)) b).trans (C.cone_le_cost a b))
  · intro x hx
    have e := ((C.root_optimal hx _).mp (opt _)).1
    change rep (root (C.centre (rep x))) = rep x
    rw [e, hx _ (ht x)]
  · intro a
    exact ⟨_, hr (C.centre a), rfl⟩

/-- Even without assuming idempotence, every simultaneous improvement
must retain an optimal answer centred at each root. -/
theorem root_necessary (T : A → A) (h : ∀ a b, C.cost (T a) b ≤ C.cost a b)
    {x : Word n} (hx : C.Root x) :
    ∃ a, C.centre (T a) = x ∧ ∀ b, C.cost (T a) b = C.cone x b := by
  obtain ⟨a, ha⟩ := C.attained x
  exact ⟨a, (C.root_optimal hx _).mp (le_antisymm ((h a x).trans ha.le) (C.best_le _ _))⟩

section Comparison

open scoped Classical
noncomputable section

def apart {X : Type*} (x y : X) : ℕ := if x = y then 0 else 1

omit [Fintype A] [Nonempty A] in
theorem apart_map (T : A → D) (x y : A) : apart (T x) (T y) ≤ apart x y := by
  by_cases e : x = y
  · simp [e, apart]
  · simp only [apart, if_neg e]
    split <;> decide

variable (E : Catalogue n D) [Fintype D] [Nonempty D]

def Replaces (ε : ℕ) : Prop :=
  ∃ T : A → D, (∀ a b, E.cost (T a) b ≤ C.cost a b + ε) ∧
    (∀ a a', apart (T a) (T a') ≤ apart a a')

/-- Natural subtraction takes the positive part before the maximum. -/
def defect := Finset.univ.sup' Finset.univ_nonempty (fun b => E.best b - C.best b)

theorem defect_le_iff (ε : ℕ) :
    C.defect E ≤ ε ↔ ∀ b, E.best b ≤ C.best b + ε := by
  unfold defect
  rw [Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left, Nat.sub_le_iff_le_add, add_comm ε]

/-- A single substitution, independent of the question, realizes the
pointwise bound. It can even be chosen to land in the target core. -/
theorem replace_into_roots (ε : ℕ) (h : C.defect E ≤ ε) :
    ∃ T : A → D, (∀ a b, E.cost (T a) b ≤ C.cost a b + ε) ∧
      (∀ a, E.Root (E.centre (T a))) := by
  choose rep opt using E.attained
  obtain ⟨R, improve, _, image⟩ := E.root_retraction rep opt
  refine ⟨fun a => R (rep (C.centre a)), ?_, ?_⟩
  · intro a b
    apply (improve _ _).trans
    apply (E.variation _ (C.centre a) b).trans
    rw [opt]
    have hi := (C.defect_le_iff E ε).mp h (C.centre a)
    have lo := C.best_le a (C.centre a)
    rw [C.cost_centre] at lo
    unfold cost
    omega
  · intro a
    obtain ⟨x, hx, e⟩ := image (rep (C.centre a))
    change E.Root (E.centre (R (rep (C.centre a))))
    rw [e, ((E.root_optimal hx _).mp (opt x)).1]
    exact hx

theorem replaces_iff (ε : ℕ) : C.Replaces E ε ↔ C.defect E ≤ ε := by
  constructor
  · rintro ⟨T, h, _⟩
    apply (C.defect_le_iff E ε).mpr
    intro b
    obtain ⟨a, ha⟩ := C.attained b
    rw [← ha]
    exact (E.best_le _ b).trans (h a b)
  · intro h
    obtain ⟨T, ht, _⟩ := C.replace_into_roots E ε h
    exact ⟨T, ht, apart_map T⟩

theorem least_defect : IsLeast {ε | C.Replaces E ε} (C.defect E) :=
  ⟨(C.replaces_iff E _).mpr le_rfl, fun ε h => (C.replaces_iff E ε).mp h⟩

/-- A test on m variables has k measurements. Repeating a variable
in either kind of measurement identifies the corresponding answer. -/
abbrev Measurement (n m : ℕ) := (Fin m × Word n) ⊕ (Fin m × Fin m)

variable {m k : ℕ}

def read (a : Fin m → A) : Measurement n m → ℕ
  | .inl (i, b) => C.cost (a i) b
  | .inr (i, j) => apart (a i) (a j)

def score (q : Fin k → Measurement n m) (w : Fin k → ℝ) (a : Fin m → A) : ℝ :=
  ∑ i, w i * (C.read a (q i) : ℝ)

def minimum (q : Fin k → Measurement n m) (w : Fin k → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (C.score q w)

theorem test_bound (q : Fin k → Measurement n m) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1) :
    E.minimum q w ≤ C.minimum q w + (C.defect E : ℝ) := by
  obtain ⟨T, ht, hd⟩ := (C.least_defect E).1
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (C.score q w)
  have point (u : Measurement n m) :
      E.read (T ∘ a) u ≤ C.read a u + C.defect E := by
    rcases u with ⟨i, b⟩ | ⟨i, j⟩
    · exact ht (a i) b
    · exact (hd (a i) (a j)).trans (Nat.le_add_right _ _)
  unfold minimum
  rw [ha]
  apply (Finset.inf'_le (E.score q w) (Finset.mem_univ (T ∘ a))).trans
  calc
    E.score q w (T ∘ a) ≤ ∑ i, w i * ((C.read a (q i) : ℝ) + C.defect E) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr (point _)
    _ = C.score q w a + (C.defect E : ℝ) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, one, one_mul, score]

def single (b : Word n) : Fin 1 → Measurement n 1 := fun _ => .inl (0, b)

theorem minimum_single (b : Word n) :
    C.minimum (single b) (fun _ => 1) = (C.best b : ℝ) := by
  have val (a : Fin 1 → A) :
      C.score (single b) (fun _ => 1) a = (C.cost (a 0) b : ℝ) := by
    simp [score, single, read]
  unfold minimum
  apply le_antisymm
  · obtain ⟨a, ha⟩ := C.attained b
    apply (Finset.inf'_le _ (Finset.mem_univ (fun _ : Fin 1 => a))).trans
    rw [val, ha]
  · apply Finset.le_inf'
    intro a _
    rw [val]
    exact Nat.cast_le.mpr (C.best_le _ _)

/-- The same number is the least nonnegative real bound on all
increases in the minima of normalized nonnegative weighted tests. -/
theorem weighted_defect :
    IsLeast {δ : ℝ | 0 ≤ δ ∧ ∀ m k (q : Fin k → Measurement n m) (w : Fin k → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → E.minimum q w ≤ C.minimum q w + δ}
      (C.defect E : ℝ) := by
  refine ⟨⟨Nat.cast_nonneg _, fun _ _ => C.test_bound E⟩, ?_⟩
  rintro δ ⟨hδ, bound⟩
  obtain ⟨b, _, eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b => E.best b - C.best b)
  unfold defect
  rw [eq]
  by_cases h : C.best b ≤ E.best b
  · have hb := bound 1 1 (single b) (fun _ => 1) (fun _ => zero_le_one)
      (by simp)
    rw [E.minimum_single, C.minimum_single] at hb
    rw [Nat.cast_sub h, sub_le_iff_le_add']
    exact hb
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
    exact hδ

end
end Comparison
end Catalogue

/-- A presentation of the marked problem inside a larger answer set.
The decoder lowers all prices at once. Distinct answers are at least one
unit apart and the marked answers form a clique. -/
structure Presentation {A : Type*} (C : Catalogue n A) (F : Type*) where
  mark : A → F
  decode : F → A
  fixes : ∀ a, decode (mark a) = a
  value : F → Word n → ℕ
  exact_value : ∀ a b, value (mark a) b = C.cost a b
  improve : ∀ x b, C.cost (decode x) b ≤ value x b
  dist : F → F → ℕ
  self_dist : ∀ x, dist x x = 0
  separated : ∀ x y, x ≠ y → 1 ≤ dist x y
  clique : ∀ a a', dist (mark a) (mark a') ≤ 1

namespace Presentation

open Catalogue
open scoped Classical

variable {A D F G : Type*} {C : Catalogue n A} {E : Catalogue n D}
variable (P : Presentation C F) (Q : Presentation E G)

/-- Every catalogue itself supplies a presentation, with the
identity as both marking and decoding. -/
noncomputable def canonical (C : Catalogue n A) : Presentation C A where
  mark := id
  decode := id
  fixes _ := rfl
  value := C.cost
  exact_value _ _ := rfl
  improve _ _ := le_rfl
  dist := apart
  self_dist x := by simp [apart]
  separated x y h := by simp [apart, h]
  clique x y := by
    unfold apart
    split <;> decide

theorem decode_bound (x y : F) : apart (P.decode x) (P.decode y) ≤ P.dist x y := by
  unfold apart
  split
  · exact Nat.zero_le _
  · rename_i h
    exact P.separated x y (fun e => h (congrArg _ e))

theorem mark_bound (a a' : A) : P.dist (P.mark a) (P.mark a') ≤ apart a a' := by
  by_cases e : a = a'
  · simp [e, apart, P.self_dist]
  · simpa [apart, e] using P.clique a a'

def Replaces (ε : ℕ) : Prop :=
  ∃ T : F → G, (∀ x b, Q.value (T x) b ≤ P.value x b + ε) ∧
    (∀ x y, Q.dist (T x) (T y) ≤ P.dist x y)

/-- Substitution in either direction survives the addition of all
unmarked answers, without changing the uniform error. -/
theorem replaces_iff (ε : ℕ) : P.Replaces Q ε ↔ C.Replaces E ε := by
  constructor
  · rintro ⟨T, ht, hd⟩
    refine ⟨fun a => Q.decode (T (P.mark a)), ?_, apart_map _⟩
    intro a b
    rw [← P.exact_value]
    exact (Q.improve _ _).trans (ht _ _)
  · rintro ⟨T, ht, hd⟩
    refine ⟨fun x => Q.mark (T (P.decode x)), ?_, ?_⟩
    · intro x b
      rw [Q.exact_value]
      exact (ht _ _).trans (Nat.add_le_add_right (P.improve _ _) _)
    · intro x y
      exact (Q.mark_bound _ _).trans ((hd _ _).trans (P.decode_bound _ _))

theorem least_defect [Fintype A] [Nonempty A] [Fintype D] [Nonempty D] :
    IsLeast {ε | P.Replaces Q ε} (C.defect E) := by
  simp only [P.replaces_iff Q]
  exact C.least_defect E

variable {m k : ℕ}

def read (x : Fin m → F) : Measurement n m → ℕ
  | .inl (i, b) => P.value (x i) b
  | .inr (i, j) => P.dist (x i) (x j)

noncomputable def score (q : Fin k → Measurement n m) (w : Fin k → ℝ) (x : Fin m → F) : ℝ :=
  ∑ i, w i * (P.read x (q i) : ℝ)

/-- All nonnegative tests attain exactly the marked minimum, even
without a finiteness assumption on the larger answer set. -/
theorem minimum [Fintype A] [Nonempty A] (q : Fin k → Measurement n m) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) : IsLeast (Set.range (P.score q w)) (C.minimum q w) := by
  have improves (x : Fin m → F) : C.score q w (P.decode ∘ x) ≤ P.score q w x := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    apply Nat.cast_le.mpr
    rcases q i with ⟨j, b⟩ | ⟨j, l⟩
    · exact P.improve _ _
    · exact P.decode_bound _ _
  have lower (x : Fin m → F) : C.minimum q w ≤ P.score q w x :=
    (Finset.inf'_le (C.score q w) (Finset.mem_univ _)).trans (improves x)
  refine ⟨?_, ?_⟩
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (C.score q w)
    refine ⟨P.mark ∘ a, le_antisymm ?_ (lower _)⟩
    unfold Catalogue.minimum
    rw [ha]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    apply Nat.cast_le.mpr
    rcases q i with ⟨j, b⟩ | ⟨j, l⟩
    · exact (P.exact_value _ _).le
    · exact P.mark_bound _ _
  · rintro _ ⟨x, rfl⟩
    exact lower x

end Presentation

section PairLift

def words (B : ℕ) (c : Word n → ℕ) : Catalogue n (Word n) :=
  ⟨id, fun x => B + c x⟩

variable {F : Type*} {B : ℕ} {c : Word n → ℕ} (P : Presentation (words B c) F)

def total (a b : Word n) (x : F) := P.value x a + P.value x b

theorem total_mark (a b y : Word n) :
    total P a b (P.mark y) = joint B c a b y := by
  unfold total
  rw [P.exact_value, P.exact_value]
  rfl

theorem total_bound (a b : Word n) (x : F) :
    joint B c a b (P.decode x) ≤ total P a b x :=
  Nat.add_le_add (P.improve x a) (P.improve x b)

theorem total_minimum (hc : ∀ x, c x ≤ 1) (a b : Word n) :
    ∃ t, IsLeast {k | ∃ y, Between a b y ∧ c y = k} t ∧
      IsLeast (Set.range (total P a b)) (2 * B + 2 * ham a b + 2 * t) := by
  obtain ⟨t, ht, ⟨y, hy⟩, lower⟩ := pair_minimum B c hc a b
  refine ⟨t, ht, ⟨P.mark y, (total_mark P a b y).trans hy⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (lower ⟨_, rfl⟩).trans (total_bound P a b x)

/-- The extra rigidity used for counting. Each bit must have a
matching setting at which decoding is tight. -/
def Rigid : Prop :=
  ∀ x, (∀ i, ∃ b : Word n, P.decode x i = b i ∧
    P.value x b = price B c (P.decode x) b) → x = P.mark (P.decode x)

theorem rigid_canonical (B : ℕ) (c : Word n → ℕ) :
    Rigid (Presentation.canonical (words B c)) := fun _ _ => rfl

/-- The retraction alone gives the value. With bitwise rigidity it
also gives the exact set of answers, with no multiplicity. -/
theorem total_iff (hc : ∀ x, c x ≤ 1) (rigid : Rigid P) (a b : Word n) (x : F) :
    (∀ u, total P a b x ≤ total P a b u) ↔
      ∃! y, x = P.mark y ∧ Between a b y ∧ ∀ z, Between a b z → c y ≤ c z := by
  constructor
  · intro h
    have bound (z) : total P a b x ≤ joint B c a b z :=
      (h (P.mark z)).trans (total_mark P a b z).le
    obtain ⟨hy, hmin⟩ := (pair_iff B c hc a b (P.decode x)).mp
      (fun z => (total_bound P a b x).trans (bound z))
    have eq : x = P.mark (P.decode x) := by
      have ha : price B c (P.decode x) a ≤ P.value x a := P.improve x a
      have hb : price B c (P.decode x) b ≤ P.value x b := P.improve x b
      have hs := bound (P.decode x)
      unfold total joint at hs
      apply rigid
      intro i
      by_cases e : P.decode x i = a i
      · exact ⟨a, e, by omega⟩
      · have ne : a i ≠ b i := fun k => e (hy i k)
        refine ⟨b, ?_, by omega⟩
        revert e ne
        cases P.decode x i <;> cases a i <;> cases b i <;> decide
    refine ⟨P.decode x, ⟨eq, hy, hmin⟩, ?_⟩
    rintro y ⟨rfl, _, _⟩
    exact (P.fixes y).symm
  · rintro ⟨y, ⟨rfl, hy, hmin⟩, _⟩ u
    rw [total_mark]
    exact ((pair_iff B c hc a b y).mpr ⟨hy, hmin⟩ _).trans (total_bound P a b u)

end PairLift

section ZeroCharge

variable {F : Type*} {B : ℕ} {c : Word n → ℕ} (P : Presentation (words B c) F)

theorem single_iff (hc : ∀ x, c x ≤ 1) (rigid : Rigid P) (b : Word n) (x : F) :
    (∀ u, P.value x b ≤ P.value u b) ↔ x = P.mark b := by
  constructor
  · intro h
    obtain ⟨y, ⟨e, hy, _⟩, _⟩ := (total_iff P hc rigid b b x).mp
      (fun u => Nat.add_le_add (h u) (h u))
    exact e.trans (congrArg P.mark (funext (fun i => hy i rfl)))
  · rintro rfl u
    rw [P.exact_value]
    apply le_trans _ (P.improve u b)
    change price B c b b ≤ price B c (P.decode u) b
    unfold price
    rw [ham_self]
    by_cases e : P.decode u = b
    · simp [e]
    have ne := mt (ham_eq_zero (P.decode u) b).mp e
    have := hc b
    omega

theorem low_iff (hc : ∀ x, c x ≤ 1) (rigid : Rigid P) (a b : Word n) (x : F) :
    total P a b x = 2 * B + 2 * ham a b ↔
      ∃ y, x = P.mark y ∧ Between a b y ∧ c y = 0 := by
  constructor
  · intro low
    have h (u) : total P a b x ≤ total P a b u := by
      apply le_trans _ (total_bound P a b u)
      rw [joint_formula, low]
      omega
    obtain ⟨y, ⟨e, hy, _⟩, _⟩ := (total_iff P hc rigid a b x).mp h
    rw [e, total_mark, joint_formula] at low
    exact ⟨y, e, hy, by omega⟩
  · rintro ⟨y, rfl, hy, hzero⟩
    rw [total_mark, joint_formula, (misses_eq_zero _ _ _).mpr hy, hzero]
    omega

end ZeroCharge

namespace Verifier

variable {m : ℕ}

/-- The public input, two marker bits and the witness. -/
def tag (x : Word n) (h : Word m) : Word (n + (m + 2)) :=
  Fin.append x (Fin.cons false (Fin.cons true h))

def endpoint (m : ℕ) (x : Word n) (σ : Bool) : Word (n + (m + 2)) :=
  Fin.append x (fun _ => σ)

theorem tag_inj (x : Word n) {h k : Word m} (e : tag x h = tag x k) : h = k := by
  funext i
  have t := congrFun e (Fin.natAdd n i.succ.succ)
  simpa [tag, Fin.append_right] using t

theorem tag_ne (x : Word n) (h : Word m) (σ : Bool) : tag x h ≠ endpoint m x σ := by
  intro e
  have h₀ := congrFun e (Fin.natAdd n 0)
  have h₁ := congrFun e (Fin.natAdd n (Fin.succ (0 : Fin (m + 1))))
  simp [tag, endpoint, Fin.append_right] at h₀ h₁
  exact Bool.false_ne_true (h₀.symm.trans h₁)

theorem between_tag (x z : Word n) (h : Word m) :
    Between (endpoint m x false) (endpoint m x true) (tag z h) ↔ z = x := by
  constructor
  · intro hy
    funext i
    have e := hy (Fin.castAdd (m + 2) i) (by simp [endpoint])
    simpa [endpoint, tag] using e
  · rintro rfl i
    induction i using Fin.addCases with
    | left j => simp [tag, endpoint]
    | right j => simp [endpoint]

variable (V : Word n → Word m → Bool)

/-- Charge zero precisely on correctly marked accepting words. -/
def fee (y : Word (n + (m + 2))) : ℕ :=
  if ∃ x h, y = tag x h ∧ V x h = true then 0 else 1

theorem fee_le (y) : fee V y ≤ 1 := by
  unfold fee
  split <;> decide

variable {F : Type*} {B : ℕ} (P : Presentation (words B (fee V)) F)

def Low (x : Word n) (u : F) : Prop :=
  total P (endpoint m x false) (endpoint m x true) u =
    2 * B + 2 * ham (endpoint m x false) (endpoint m x true)

theorem low_answers (rigid : Rigid P) (x : Word n) (u : F) :
    Low V P x u ↔ ∃ h, V x h = true ∧ u = P.mark (tag x h) := by
  unfold Low
  rw [low_iff P (fee_le V) rigid]
  constructor
  · rintro ⟨y, e, hy, hz⟩
    unfold fee at hz
    split at hz
    · rename_i accepts
      obtain ⟨z, h, rfl, hv⟩ := accepts
      obtain rfl := (between_tag _ _ _).mp hy
      exact ⟨h, hv, e⟩
    · contradiction
  · rintro ⟨h, hv, rfl⟩
    refine ⟨tag x h, rfl, (between_tag _ _ _).mpr rfl, ?_⟩
    exact if_pos ⟨x, h, rfl, hv⟩

/-- The actual bijection at the lower price, allowing an empty
accepting set on either side. -/
noncomputable def witnessEquiv (rigid : Rigid P) (x : Word n) :
    {h // V x h = true} ≃ {u // Low V P x u} := by
  let f : {h // V x h = true} → {u // Low V P x u} :=
    fun h => ⟨P.mark (tag x h.1), (low_answers V P rigid x _).mpr ⟨h.1, h.2, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro h k e
    have he : P.mark (tag x h.val) = P.mark (tag x k.val) := congrArg Subtype.val e
    have hd := congrArg P.decode he
    rw [P.fixes, P.fixes] at hd
    exact Subtype.ext (tag_inj _ hd)
  · rintro ⟨u, hu⟩
    obtain ⟨h, hv, rfl⟩ := (low_answers V P rigid _ _).mp hu
    exact ⟨⟨h, hv⟩, rfl⟩

theorem one_move (rigid : Rigid P) (x : Word n) {u : F} (hu : Low V P x u) (σ : Bool) :
    P.dist u (P.mark (endpoint m x σ)) = 1 := by
  obtain ⟨h, _, rfl⟩ := (low_answers V P rigid _ _).mp hu
  refine le_antisymm (P.clique _ _) (P.separated _ _ ?_)
  intro e
  have hd := congrArg P.decode e
  rw [P.fixes, P.fixes] at hd
  exact tag_ne x h σ hd

end Verifier

namespace Presentation

variable {A F : Type*} {C : Catalogue n A} (P : Presentation C F)

def Contracts (R : F → F) : Prop :=
  (∀ u b, P.value (R u) b ≤ P.value u b) ∧
    ∀ u v, P.dist (R u) (R v) ≤ P.dist u v

/-- Minimality is inclusion-minimality of the image among contractions. -/
def Core (R : F → F) : Prop :=
  P.Contracts R ∧ ∀ S, P.Contracts S → Set.range S ⊆ Set.range R → Set.range R ⊆ Set.range S

theorem lift_contracts (T : A → A) (h : ∀ a b, C.cost (T a) b ≤ C.cost a b) :
    P.Contracts (P.mark ∘ T ∘ P.decode) := by
  constructor
  · intro u b
    simp only [Function.comp_apply, P.exact_value]
    exact (h _ _).trans (P.improve _ _)
  · intro u v
    exact (P.mark_bound _ _).trans ((Catalogue.apart_map T _ _).trans (P.decode_bound u v))

variable [Fintype A] [Nonempty A]

theorem lower (u : F) (x : Word n) : C.best x ≤ P.value u x :=
  (C.best_le _ _).trans (P.improve u x)

theorem centre_of_root {u : F} {x : Word n} (hx : C.Root x) (hu : P.value u x = C.best x) :
    C.centre (P.decode u) = x :=
  ((C.root_optimal hx _).mp (le_antisymm ((P.improve u x).trans hu.le) (C.best_le _ _))).1

theorem keeps_optimum {R : F → F} (hr : P.Contracts R) {u : F} {x : Word n}
    (hu : P.value u x = C.best x) : P.value (R u) x = C.best x :=
  le_antisymm ((hr.1 _ _).trans hu.le) (P.lower _ _)

/-- The root core characterization for the full presentation. This
direction needs no assumption that an optimum at a root is marked. -/
theorem core_image {R : F → F} (hr : P.Core R) (u : F) :
    ∃ x, C.Root x ∧ P.value (R u) x = C.best x ∧
      ∀ v, P.value (R v) x = C.best x → R v = R u := by
  choose rep opt using C.attained
  obtain ⟨T, ht, _, im⟩ := C.root_retraction rep opt
  let S := P.mark ∘ T ∘ P.decode
  have hs : P.Contracts S := P.lift_contracts T ht
  have hcomp : P.Contracts (R ∘ S) :=
    ⟨fun v b => (hr.1.1 (S v) b).trans (hs.1 v b),
      fun v w => (hr.1.2 (S v) (S w)).trans (hs.2 v w)⟩
  have sub : Set.range (R ∘ S) ⊆ Set.range R := by
    rintro _ ⟨v, rfl⟩
    exact ⟨S v, rfl⟩
  have image (v : F) : ∃ x, C.Root x ∧ R v = R (P.mark (rep x)) ∧
      P.value (R v) x = C.best x := by
    obtain ⟨w, hw⟩ := hr.2 _ hcomp sub ⟨v, rfl⟩
    obtain ⟨x, hx, eq⟩ := im (P.decode w)
    change R (P.mark (T (P.decode w))) = R v at hw
    rw [eq] at hw
    refine ⟨x, hx, hw.symm, ?_⟩
    rw [← hw]
    exact P.keeps_optimum hr.1 ((P.exact_value _ _).trans (opt x))
  obtain ⟨x, hx, eu, hu⟩ := image u
  refine ⟨x, hx, hu, ?_⟩
  intro v hv
  obtain ⟨y, hy, ev, hyv⟩ := image v
  have eq := (P.centre_of_root hy hyv).symm.trans (P.centre_of_root hx hv)
  rw [eq] at ev
  exact ev.trans eu.symm

/-- Minimality already forces every answer in the image to be fixed. -/
theorem core_idempotent {R : F → F} (hr : P.Core R) (u : F) : R (R u) = R u := by
  obtain ⟨_, _, hu, uniq⟩ := P.core_image hr u
  exact uniq _ (P.keeps_optimum hr.1 hu)

/-- Reading the centre gives a bijection from any core to the roots. -/
noncomputable def rootEquiv {R : F → F} (hr : P.Core R) :
    Set.range R ≃ {x // C.Root x} := by
  have root (u : Set.range R) : C.Root (C.centre (P.decode u.val)) := by
    obtain ⟨u, v, rfl⟩ := u
    obtain ⟨x, hx, hu, _⟩ := P.core_image hr v
    rw [P.centre_of_root hx hu]
    exact hx
  let f : Set.range R → {x // C.Root x} :=
    fun u => ⟨C.centre (P.decode u.val), root u⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ e
    obtain ⟨x, hx, hu, uniq⟩ := P.core_image hr u
    obtain ⟨y, hy, hv, _⟩ := P.core_image hr v
    have hxy : C.centre (P.decode (R u)) = C.centre (P.decode (R v)) := congrArg Subtype.val e
    rw [P.centre_of_root hx hu, P.centre_of_root hy hv] at hxy
    subst y
    exact Subtype.ext (uniq v hv).symm
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := C.attained x
    have e : P.value (R (P.mark a)) x = C.best x :=
      P.keeps_optimum hr.1 ((P.exact_value _ _).trans ha)
    exact ⟨⟨_, P.mark a, rfl⟩, Subtype.ext (P.centre_of_root hx e)⟩

/-- If every root optimum is marked, a core has exactly the root
profiles. Distinct root representatives have distance one. -/
theorem core_profiles {R : F → F} (hr : P.Core R)
    (marked : ∀ x, C.Root x → ∀ u, P.value u x = C.best x → u = P.mark (P.decode u)) :
    (∀ u b, P.value (R u) b = C.cone (C.centre (P.decode (R u))) b) ∧
      (∀ u v, R u ≠ R v → P.dist (R u) (R v) = 1) := by
  have eq (u) : R u = P.mark (P.decode (R u)) := by
    obtain ⟨x, hx, hu, _⟩ := P.core_image hr u
    exact marked x hx _ hu
  constructor
  · intro u b
    obtain ⟨x, hx, hu, _⟩ := P.core_image hr u
    have e : C.cost (P.decode (R u)) x = C.best x :=
      le_antisymm ((P.improve _ _).trans hu.le) (C.best_le _ _)
    obtain ⟨hc, hp⟩ := (C.root_optimal hx _).mp e
    rw [hc, ← hp, ← P.exact_value, ← eq]
  · intro u v ne
    apply le_antisymm _ (P.separated _ _ ne)
    rw [eq u, eq v]
    exact P.clique _ _

theorem core_of_unique {R : F → F} (hr : P.Contracts R)
    (h : ∀ u, ∃ x, C.Root x ∧ P.value (R u) x = C.best x ∧
      ∀ v, P.value (R v) x = C.best x → R v = R u) : P.Core R := by
  refine ⟨hr, ?_⟩
  intro S hs sub
  rintro _ ⟨u, rfl⟩
  obtain ⟨x, _, hu, uniq⟩ := h u
  have eq := P.keeps_optimum hs hu
  obtain ⟨v, hv⟩ := sub ⟨R u, rfl⟩
  exact ⟨R u, hv.symm.trans (uniq v (hv ▸ eq))⟩

theorem core_exists : ∃ R, P.Core R ∧ ∀ u, R (R u) = R u := by
  choose rep opt using C.attained
  obtain ⟨T, ht, fix, im⟩ := C.root_retraction rep opt
  let R := P.mark ∘ T ∘ P.decode
  have image (u : F) : ∃ x, C.Root x ∧ R u = P.mark (rep x) ∧
      P.value (R u) x = C.best x := by
    obtain ⟨x, hx, e⟩ := im (P.decode u)
    have eq : R u = P.mark (rep x) := congrArg P.mark e
    exact ⟨x, hx, eq, by rw [eq, P.exact_value, opt]⟩
  refine ⟨R, P.core_of_unique (P.lift_contracts T ht) ?_, ?_⟩
  · intro u
    obtain ⟨x, hx, eu, hu⟩ := image u
    refine ⟨x, hx, hu, ?_⟩
    intro v hv
    obtain ⟨y, hy, ev, hyv⟩ := image v
    have eq := (P.centre_of_root hy hyv).symm.trans (P.centre_of_root hx hv)
    rw [eq] at ev
    exact ev.trans eu.symm
  · intro u
    obtain ⟨x, hx, eu, _⟩ := image u
    rw [eu]
    change P.mark (T (P.decode (P.mark (rep x)))) = _
    rw [P.fixes, fix x hx]

end Presentation

namespace Search

variable {H F : Type*} (V : Word n → H → Bool)

def table : Catalogue n (Word n × H) :=
  ⟨Prod.fst, fun p => if V p.1 p.2 then 0 else 1⟩

theorem one (x : Word n) (h : H) : (table V).cost (x, h) x ≤ 1 := by
  simp [Catalogue.cost, table]
  split <;> decide

theorem same_word (p : Word n × H) (x : Word n) (h : (table V).cost p x ≤ 1) :
    p.1 = x := by
  change _ + 2 * ham p.1 x ≤ 1 at h
  rw [← ham_eq_zero]
  omega

variable [Fintype H] [Nonempty H]

theorem best_le_one (x : Word n) : (table V).best x ≤ 1 := by
  obtain ⟨h⟩ := ‹Nonempty H›
  exact ((table V).best_le (x, h) x).trans (one V x h)

theorem all_roots (x : Word n) : (table V).Root x := by
  intro y e
  unfold Catalogue.Below Catalogue.cone at e
  have := best_le_one V x
  rw [← ham_eq_zero]
  omega

theorem optimal (x : Word n) (h : H) :
    (table V).cost (x, h) x = (table V).best x ↔
      ((∃ k, V x k = true) → V x h = true) := by
  constructor
  · rintro e ⟨k, hk⟩
    have bound := (table V).best_le (x, k) x
    rw [← e] at bound
    simpa [Catalogue.cost, table, hk] using bound
  · intro hsel
    apply le_antisymm _ ((table V).best_le _ _)
    obtain ⟨⟨y, k⟩, ek⟩ := (table V).attained x
    have e : y = x := same_word V (y, k) x (ek.le.trans (best_le_one V x))
    subst y
    rw [← ek]
    cases a : V x k
    · exact (one V x h).trans (by simp [Catalogue.cost, table, a])
    · have hh := hsel ⟨k, a⟩
      simp [Catalogue.cost, table, hh]

variable (P : Presentation (table V) F)

/-- Evaluating a contraction with inclusion-minimal image on a single
dummy marked answer extracts a witness whenever one exists. -/
theorem dummy {R : F → F} (hr : P.Core R) (x : Word n) (d : H) :
    let out := P.decode (R (P.mark (x, d)))
    out.1 = x ∧ ((∃ k, V x k = true) → V x out.2 = true) := by
  let u := P.mark (x, d)
  have hx : (P.decode (R u)).1 = x := by
    apply same_word V
    apply (P.improve _ _).trans
    apply (hr.1.1 _ _).trans
    exact (P.exact_value (x, d) x).le.trans (one _ _ _)
  refine ⟨hx, ?_⟩
  obtain ⟨y, hy, eq, _⟩ := P.core_image hr u
  have e : y = x := (P.centre_of_root hy eq).symm.trans hx
  subst y
  apply (optimal V x (P.decode (R u)).2).mp
  have p : (x, (P.decode (R u)).2) = P.decode (R u) := Prod.ext hx.symm rfl
  rw [p]
  exact le_antisymm ((P.improve _ _).trans eq.le) ((table V).best_le _ _)

/-- In the reverse direction a selector gives an explicit retraction
with inclusion-minimal image. -/
theorem from_selector (select : Word n → H)
    (ok : ∀ x, (∃ k, V x k = true) → V x (select x) = true) :
    let R := fun u => P.mark ((P.decode u).1, select (P.decode u).1)
    P.Core R ∧ ∀ u, R (R u) = R u := by
  let T := fun p : Word n × H => (p.1, select p.1)
  let R := P.mark ∘ T ∘ P.decode
  have tight (x : Word n) : (table V).cost (x, select x) x = (table V).best x :=
    (optimal V x _).mpr (ok x)
  have ht (p : Word n × H) (b) : (table V).cost (T p) b ≤ (table V).cost p b := by
    have eq := ((table V).root_optimal (all_roots V p.1) _).mp (tight p.1)
    exact (eq.2 b).le.trans ((table V).cone_le_cost p b)
  refine ⟨P.core_of_unique (P.lift_contracts T ht) ?_, ?_⟩
  · intro u
    let x := (P.decode u).1
    refine ⟨x, all_roots V x, (P.exact_value _ _).trans (tight x), ?_⟩
    intro v hv
    have e : (P.decode (R v)).1 = x := P.centre_of_root (all_roots V x) hv
    simp only [R, Function.comp_apply, P.fixes, T] at e
    change P.mark ((P.decode v).1, select (P.decode v).1) = P.mark (x, select x)
    rw [e]
  · intro u
    simp only [P.fixes]

end Search

end Cones18
