import Arithmetic.Bases.LabelledGirth.RotaGirthDef
import Arithmetic.Bases.Arrays.RotaExchange

/-! Shared interfaces for the high-girth theorem with arbitrary multiplicities. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]

/-- Number of occurrences of a physical point. -/
def freq (T : ι → Set β) (p : β) : ℕ := {i | p ∈ T i}.ncard

/-- Exterior counts on a collection of rows, counting occurrences. -/
def loss (T : ι → Set β) (G : Set β) : ℕ := ∑ i, (T i \ G).ncard

/-- The maximum occurrence count of an active name is one millionth of the width. -/
def light (T : ι → Set β) (b : ℕ) : Set β := {p | 10^6 * freq T p ≤ b}

def common (T : ι → Set β) (b : ℕ) : Set β := {p | freq T p = b}

def outside (T : ι → Set β) (A : Set ι) (G : Set β) : ℕ :=
  ∑ i ∈ A.toFinset, (T i \ G).ncard

/-- A rectangular arrangement on a single column block. -/
def Arranged (T : ι → Set β) {b : ℕ} (X : ι → Fin b → β) : Prop :=
  ∀ i, Function.Injective (X i) ∧ Set.range (X i) = T i

/-- Input to the passive and buffer arrangement. The fixed labels of a buffer row
are prescribed as a subset, without any prescribed columns. -/
structure Frame (M : Matroid β) (T : ι → Set β) (n b v : ℕ)
    (A J : Set ι) (F W : Set β) (P : ι → Set β) : Prop where
  rows : Fintype.card ι = n
  ground : M.E = univ
  rank : M.eRank = n
  flat : Closed M F
  large : 10^8 ≤ v
  big : v^20 * n ≤ b^2
  width : b ≤ n
  pos : 0 < b
  group : J.ncard = b
  separate : Disjoint A J
  sizes : ∀ i, (T i).ncard = b
  bound : ∀ p, freq T p ≤ b
  active : ∀ i ∈ A, T i ⊆ light T b
  passive : ∀ i ∉ A, i ∉ J → b ≤ v * (T i ∩ light T b).ncard
  buffer : ∀ i ∈ J, T i \ W ⊆ light T b
  fixed : ∀ i ∈ J, P i ⊆ T i
  indep : ∀ i ∈ J, M.Indep (P i)
  cover : ∀ i ∈ J, M.closure (F ∪ P i) = univ
  small : ∀ i ∈ J, v^4 * (P i).ncard ≤ b
  mark : ∀ i ∈ J, T i ∩ W ⊆ P i
  only : ∀ i ∉ J, Disjoint (T i) W
  private_count : ∀ i ∈ J, ∀ p ∈ P i \ W, v^2 * freq T p ≤ b

/-- Data retained for routing after freezing the complement of A. -/
structure Fixed (M : Matroid β) (T : ι → Set β) (b : ℕ)
    (A : Set ι) (F : Set β) (X : ι → Fin b → β) : Prop where
  arranged : Arranged T X
  clean : ∀ j, Set.InjOn (fun i ↦ X i j) Aᶜ
  cover : ∀ j, M.closure (F ∪ (fun i ↦ X i j) '' Aᶜ) = univ
  scarce : ∀ i ∈ A, ∀ j, 200 * (T i ∩ (fun i ↦ X i j) '' Aᶜ).ncard ≤ b

/-- Active spread for the routing theorem in one block. -/
structure Mobile (M : Matroid β) (T : ι → Set β) (n d b : ℕ)
    (A : Set ι) (F : Set β) : Prop where
  rows : Fintype.card ι = n
  ground : M.E = univ
  rank : M.eRank = n
  high : HighGirth M n d
  flat : Closed M F
  pos : 0 < d
  many : 10^9 * d ≤ A.ncard
  few : 10^5 * A.ncard ≤ b
  active : ∀ i ∈ A, T i ⊆ light T b
  inside : ∀ i ∈ A, T i ⊆ F
  spread : ∀ G, Closed M G → G ⊆ F → common T b ⊆ G →
    10^8 * b * min (10*d) (rk M F - rk M G) ≤ outside T A G

def FrameAssertion (β ι : Type*) [Fintype β] [Fintype ι] : Prop :=
  ∀ (M : Matroid β) (T : ι → Set β) (n b v : ℕ)
    (A J : Set ι) (F W : Set β) (P : ι → Set β),
    Frame M T n b v A J F W P → ∃ X, Fixed M T b A F X

def MobileAssertion (β ι : Type*) [Fintype β] [Fintype ι] : Prop :=
  ∀ (M : Matroid β) (T : ι → Set β) (n d b : ℕ)
    (A : Set ι) (F : Set β) (X : ι → Fin b → β),
    Mobile M T n d b A F → Fixed M T b A F X →
    ∃ Y : ι → Fin b → β, Arranged T Y ∧ ∀ j, M.IsBase (range fun i ↦ Y i j)

/-- General cut counting on a restriction modulo a flat. -/
def CutAssertion (β ι : Type*) [Fintype β] [Fintype ι] : Prop :=
  ∀ (M : Matroid β) (T : ι → Set β) (F V : Set β) (n w z : ℕ),
    M.E = univ → Fintype.card ι = n → Fintype.card β ≤ n^2 → 2 ≤ n →
    0 < w → w ≤ n → w ≤ z → Closed M F → V ⊆ F → (∀ i, T i ⊆ F) →
    (∀ G, Closed M G → G ⊆ F → V ⊆ G → w * (rk M F - rk M G) ≤ loss T G) →
    {G | Closed M G ∧ G ⊆ F ∧ V ⊆ G ∧ loss T G ≤ z}.ncard ≤ n^(20 * (z / w))

end Rota.Full
