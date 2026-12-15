import Arithmetic.Bases.RepeatedPoints.RotaFullDef

/-! Interfaces for the division into blocks and the flat construction. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
    {n d L h k m : ℕ}

/-- A block belongs to a half-region of a region. -/
abbrev Block (L h : ℕ) := (Fin L × Bool) × Fin h

/-- Absolute choices common to all parts of the proof. -/
structure Params (n d L h k m : ℕ) : Prop where
  lo : 10^150 ≤ L
  hi : L^300 ≤ h
  blocks : 2*L*h = k
  active : n / k^5 = m
  pos : 1 ≤ d
  large : k^100 * d ≤ n

structure Inputs (B : ι → Set β) (n : ℕ) : Prop where
  rows : Fintype.card ι = n
  cols : Fintype.card β ≤ n^2
  sizes : ∀ i, (B i).ncard = n
  support : ∀ p, 0 < freq B p
  far : ∀ S : Set β, S.ncard ≤ n → n^2 ≤ 10^120 * loss B S

def heavy (B : ι → Set β) (n k : ℕ) : Set β :=
  {p | n ≤ k^2 * freq B p}

def ultra (B : ι → Set β) (n L : ℕ) : Set β :=
  {p | 8*L*n < 8*L*freq B p + n}

def gapWeight (B : ι → Set β) (n L : ℕ) (a : Bool) (p : β) : ℝ :=
  ((n : ℝ) - freq B p) / ((freq B p : ℝ) - if a then (n : ℝ) / L else 0)

/-- The two weighted sums control the deficits of ultra points in a passive block
both when a row has an active region elsewhere and when it does not. -/
def GapBalance (B : ι → Set β) (n L k : ℕ) (gap : β → Fin L × Bool) : Prop :=
  ∀ (i : ι) (a : Bool) (g : Fin L × Bool),
  |(∑ p ∈ (B i ∩ ultra B n L ∩ {p | gap p = g}).toFinset, gapWeight B n L a p)
    - (∑ p ∈ (B i ∩ ultra B n L).toFinset, gapWeight B n L a p) / (2 * L)| ≤
      (n : ℝ) / k^5

/-- Initial selection of rows and preliminary gap halves. -/
structure Groups (B : ι → Set β) (n L h k m : ℕ)
    (size : Block L h → ℕ) (buffer : ι → Block L h)
    (active : Fin L → Set ι) (gap : β → Fin L × Bool) : Prop where
  width : ∀ s, n / k ≤ size s ∧ size s ≤ n / k + 1
  card : ∀ s, {i | buffer i = s}.ncard = size s
  total : ∑ s, size s = n
  count : ∀ r, (active r).ncard = m
  disjoint : ∀ r t, r ≠ t → Disjoint (active r) (active t)
  distinct : ∀ r, ∀ i ∈ active r, (buffer i).1.1 ≠ r
  few : ∀ p ∈ heavy B n k, ∀ s, k * {i | buffer i = s ∧ p ∈ B i}.ncard ≤ 2 * freq B p
  many : ∀ p ∈ heavy B n k, ∀ r, freq B p * m ≤ 2*n * {i ∈ active r | p ∈ B i}.ncard
  spread : ∀ i r, m*n ≤ (2*10^120) * ∑ j ∈ (active r).toFinset, (B i \ B j).ncard
  gaps : ∀ r, L * {p ∈ ultra B n L | (gap p).1 = r}.ncard ≤ 2*n
  weighted : GapBalance B n L k gap

def GroupsAssertion (β ι : Type*) [Fintype β] [Fintype ι] : Prop :=
  ∀ (B : ι → Set β) (n d L h k m : ℕ), Params n d L h k m → Inputs B n →
    ∃ size buffer active gap, Groups B n L h k m size buffer active gap

def pool (B : ι → Set β) (n L : ℕ) (A : Fin L → Set ι)
    (F : Fin L → Set β) (W : Set β) (D : ι → Set β) (r : Fin L) (i : ι) : Set β :=
  if i ∈ A r then (B i ∩ F r) \ (ultra B n L ∪ W ∪ D i) else ∅

def fixedUltra (B : ι → Set β) (n L : ℕ) (W : Set β) (gap : β → Fin L × Bool)
    (g : Fin L × Bool) : Set β :=
  {p ∈ ultra B n L \ W | gap p ≠ g}

/-- Flat and spread conclusions. The new gap assignment may alter at most
n/k^20 points of the previous assignment. -/
structure Flats (M : Matroid β) (B : ι → Set β) (n d L h k m : ℕ)
    (buffer : ι → Block L h) (active : Fin L → Set ι) (oldGap : β → Fin L × Bool)
    (A : Fin L → Set ι) (F : Fin L → Set β) (W : Set β)
    (D : ι → Set β) (gap : β → Fin L × Bool) : Prop where
  retained : ∀ r, A r ⊆ active r
  many : ∀ r, m ≤ 2 * (A r).ncard
  flat : ∀ r, Closed M (F r)
  high : ∀ r, n-d ≤ rk M (F r)
  marked : ∀ p ∈ heavy B n k, p ∉ W → ∀ r, p ∈ F r
  small : k^20 * W.ncard ≤ n
  source : ∀ i, D i ⊆ B i
  heavy_reserve : ∀ i, D i ∩ heavy B n k ⊆ W
  tiny : ∀ i, (D i).ncard ≤ d
  spans : ∀ i, M.closure (F (buffer i).1.1 ∪ D i) = univ
  change : k^20 * {p | gap p ≠ oldGap p}.ncard ≤ n
  eligible : ∀ r, ∀ i ∈ A r, n ≤ 10^122 * (pool B n L A F W D r i).ncard
  spread : ∀ g : Fin L × Bool, ∀ G, Closed M G → G ⊆ F g.1 →
    fixedUltra B n L W gap g ⊆ G → n-d ≤ rk M G →
    (5*10^11)*n * (rk M (F g.1) - rk M G) ≤ loss (pool B n L A F W D g.1) G
  spread_low : ∀ g : Fin L × Bool, ∀ G, Closed M G → G ⊆ F g.1 →
    fixedUltra B n L W gap g ⊆ G → rk M G < n-d →
    n^2 ≤ k^7 * loss (pool B n L A F W D g.1) G

def FlatsAssertion (β ι : Type*) [Fintype β] [Fintype ι] : Prop :=
  ∀ (M : Matroid β) (B : ι → Set β) (n d L h k m : ℕ),
    Params n d L h k m → Inputs B n →
    M.E = univ → M.eRank = n → HighGirth M n d → (∀ i, M.IsBase (B i)) →
    ∀ size buffer active oldGap, Groups B n L h k m size buffer active oldGap →
    ∃ A F W D gap, Flats M B n d L h k m buffer active oldGap A F W D gap

end Rota.Full
