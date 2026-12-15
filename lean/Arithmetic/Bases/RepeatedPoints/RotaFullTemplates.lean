import Arithmetic.Bases.RepeatedPoints.RotaFullSetup

/-! Intermediate goals for assigning points to blocks. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

def tol (n k L j : ℕ) : ℝ := (n:ℝ) / (k * (L:ℝ)^j)

/-- A point can be assigned freely in all blocks whose slot occurs on its list.
Ultra and marked points are excluded separately. -/
def flexible (X : Config M B n d L h k m) (S : β → Set (Slot h)) (p : β)
    (s : Block L h) : Prop := X.smallPoint p ∧ slot s ∈ S p

/-- Fixed point counts, eligible blocks, and provisional assignment probabilities. -/
structure Template (X : Config M B n d L h k m) where
  S : β → Set (Slot h)
  q : β → Block L h → ℕ
  v : β → Block L h → ℝ
  w : ι → β → Block L h → ℝ
  many : ∀ p, 8*L * (S p).ncard ≥ 2*h
  small : ∀ p ∉ heavy B n k, S p = univ
  bounds : ∀ p ∉ X.W, ∀ s, q p s ≤ X.size s
  mandatory : ∀ p ∉ X.W, p ∉ ultra B n L → ∀ s, slot s ∉ S p → q p s = X.size s
  ultra_full : ∀ p ∉ X.W, p ∈ ultra B n L → ∀ s, X.gap p ≠ s.1 → q p s = X.size s
  reserve : ∀ p s, flexible X S p s → q p s = 0
  plenty : ∀ p ∉ X.W, p ∉ ultra B n L →
    (L:ℝ)^2 * ((freq B p:ℝ) - ∑ s, (q p s:ℝ)) ≤ 3*n
  ultra_all : ∀ p ∉ X.W, p ∈ ultra B n L → ∑ s, q p s = freq B p
  v_total : ∀ p ∉ X.W, ∑ s, v p s = 1
  v_lower : ∀ p ∉ X.W, ∀ s, 1 / ((k:ℝ)*L^3) ≤ v p s
  v_upper : ∀ p ∉ X.W, ∀ s, v p s ≤ (L:ℝ)^6 / k
  v_equal : ∀ p s t, flexible X S p s → flexible X S p t → v p s = v p t
  v_fixed : ∀ p ∉ X.W, ∀ s, ¬ flexible X S p s →
    |(q p s:ℝ) - freq B p * v p s| ≤ 2
  w_total : ∀ i p, p ∉ X.W → ∑ s, w i p s = 1
  w_zero : ∀ i p s, s ∉ X.passive i → w i p s = 0
  w_bound : ∀ i p, p ∉ X.W → ∀ s ∈ X.passive i, v p s ≤ w i p s ∧ w i p s ≤ 2 * v p s
  w_close : ∀ i, X.free i = ∅ → ∀ p ∉ X.W, ∀ s ∈ X.passive i,
    |w i p s - v p s| ≤ 1 / ((k:ℝ) * L^200)
  steady : ∀ i, X.steady w i (X.base i) (tol n k L 180)
  steady_eligible : ∀ i, X.steady w i (X.eligible i) (tol n k L 180)
  active_load : ∀ i, ∀ z : Slot h,
    |(∑ p ∈ (X.eligible i).toFinset, bit (z ∈ S p) / (S p).ncard)
       - ((X.eligible i).ncard:ℝ)/(2*h)| ≤ (n:ℝ)/k^9
  pairs : ∀ i, ∀ z u : Slot h,
    n ≤ L^4 * {p ∈ X.base i | X.smallPoint p ∧ z ∈ S p ∧ u ∈ S p}.ncard

abbrev Action (β ι : Type*) (L h : ℕ) := ι → β → Option (Block L h)

def placed (B : ι → Set β) (Z : Action β ι L h) (i : ι) (s : Block L h) : Set β :=
  {p ∈ B i | Z i p = some s}

def remainder (B : ι → Set β) (Z : Action β ι L h) (i : ι) : Set β :=
  {p ∈ B i | Z i p = none}

def used (B : ι → Set β) (Z : Action β ι L h) (p : β) : Set ι :=
  {i | p ∈ B i ∧ Z i p ≠ none}

def cutGoal (X : Config M B n d L h k m) (Y : Template X)
    (Z : Action β ι L h) : Prop :=
  ∀ (s : Block L h) (G : Set β), Closed M G → G ⊆ X.F s.1.1 →
    {p | p ∉ X.W ∧ Y.q p s = X.size s} ⊆ G →
    10^8 * X.size s * min (10*d) (rk M (X.F s.1.1) - rk M G) ≤
      outside (fun i ↦ placed B Z i s) (X.A s.1.1) G

/-- Selection of entries in the free rows. -/
structure Active (X : Config M B n d L h k m) (Y : Template X)
    (Z : Action β ι L h) : Prop where
  allowed : ∀ i p s, Z i p = some s →
    p ∈ X.eligible i ∧ s ∈ X.free i ∧ flexible X Y.S p s
  count : ∀ i, ∀ s ∈ X.free i, (placed B Z i s).ncard = X.size s
  steady : ∀ i, X.steady Y.w i (X.base i ∩ {p | Z i p = none}) (tol n k L 170)
  pair : ∀ i, ∀ s t : Block L h,
    n ≤ L^5 * {p ∈ X.base i | Z i p = none ∧ flexible X Y.S p s ∧ flexible X Y.S p t}.ncard
  spread : cutGoal X Y Z

/-- Data after fixing the active and buffer rows of every block. -/
structure Special (X : Config M B n d L h k m) (Y : Template X)
    (Z : Action β ι L h) : Prop where
  allowed : ∀ i p s, Z i p = some s →
    p ∈ B i ∧ s ∉ X.passive i ∧
      (flexible X Y.S p s ∨ (s = X.buffer i ∧ p ∈ X.fixed i))
  inside : ∀ i, ∀ s ∈ X.free i, placed B Z i s ⊆ X.F s.1.1
  fixed : ∀ i, ∀ p ∈ X.fixed i, Z i p = some (X.buffer i)
  count : ∀ i, ∀ s ∉ X.passive i, (placed B Z i s).ncard = X.size s
  sparse : ∀ p ∈ heavy B n k, p ∉ X.W → L^150 * (used B Z p).ncard ≤ freq B p
  light : ∀ p ∉ X.W, ∀ s, 10^7 * freq (fun i ↦ placed B Z i s) p ≤ X.size s
  steady : ∀ i, X.steady Y.w i (remainder B Z i) (tol n k L 160)
  pair : ∀ i, ∀ s t : Block L h,
    n ≤ L^6 * {p ∈ remainder B Z i | flexible X Y.S p s ∧ flexible X Y.S p t}.ncard
  spread : cutGoal X Y Z

/-- The prescribed assignments after completing the passive part. -/
structure Completed (X : Config M B n d L h k m) (Y : Template X)
    (Z : Action β ι L h) (T : Block L h → ι → Set β) : Prop where
  source : ∀ i p, p ∈ B i ↔ ∃ s, p ∈ T s i
  disjoint : ∀ i s t, s ≠ t → Disjoint (T s i) (T t i)
  count : ∀ s i, (T s i).ncard = X.size s
  special : ∀ i, ∀ s ∉ X.passive i, T s i = placed B Z i s
  fixed : ∀ p ∉ X.W, ∀ s, ¬ flexible X Y.S p s → freq (T s) p = Y.q p s
  sparse : ∀ p s, flexible X Y.S p s → 10^6 * freq (T s) p ≤ X.size s
  room : ∀ i, ∀ s ∈ X.passive i,
    X.size s ≤ L^20 * {p ∈ T s i | flexible X Y.S p s}.ncard

/-- Final block input, independent of any intermediate probability data. -/
def Plan (X : Config M B n d L h k m) (T : Block L h → ι → Set β) : Prop :=
  (∀ i p, p ∈ B i ↔ ∃ s, p ∈ T s i) ∧
  (∀ i s t, s ≠ t → Disjoint (T s i) (T t i)) ∧
  ∀ s, Frame M (T s) n (X.size s) (L^20) (X.A s.1.1)
    {i | X.buffer i = s} (X.F s.1.1) X.W X.fixed ∧
    Mobile M (T s) n d (X.size s) (X.A s.1.1) (X.F s.1.1)

end Rota.Full
