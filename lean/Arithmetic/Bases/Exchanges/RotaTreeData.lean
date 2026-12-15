import Arithmetic.Bases.Exchanges.RotaTreeState

/-!
# Sufficient local conditions for the tree argument

These conditions are stated separately so that the same tree can be used
with different families of frozen positions.
-/
noncomputable section
namespace Rota.Girth.Pivot
open Set Matroid
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l r : ι} {S A B T E : Set ι} {H : Set α} {z : α}

variable [Fintype α] [Fintype ι]

structure Boundary (M : Matroid α) (c : α → ι) (P : ι → ι → Prop)
    (X : ι → ι → α) (n : ℕ) : Prop where
  ground : M.E = Set.univ
  repair_many : ∀ {Y : ι → ι → α} {j : ι} {S : Set ι},
    Layout c Y → fixes X P Y → S.ncard ≤ n/100 →
    ¬ M.IsBase (col Y j) → Sparse n (M.closure (col Y j)) →
    ∃ Z, Layout c Z ∧ fixes Y P Z ∧ score M Y < score M Z ∧
      ∀ k ∈ S, k ≠ j → ∀ i, Z i k = Y i k
  flex_helper : ∀ {Y : ι → ι → α} {j k : ι} {S : Set ι},
    Layout c Y → fixes X P Y → S.ncard ≤ n/100 →
    ¬ M.IsBase (col Y j) → ¬ active M Y j k → Sparse n (face M Y j k) →
    ∃ i l, l ∉ S ∧ l ≠ j ∧ ¬ P i j ∧ ¬ P i l ∧ active M Y j i ∧
      Y i l ∉ face M Y j k ∧ flex M Y n l i

structure Reserve (M : Matroid α) (c : α → ι) (P : ι → ι → Prop)
    (X : ι → ι → α) (n d : ℕ) where
  F : ι → Set α
  Z : ι → Set α
  layout : Layout c X
  rows : Fintype.card ι = n
  rank : rk M Set.univ = n
  pos : 0 < d
  big : 100000*d ≤ n
  closed : ∀ j, Closed M (F j)
  spread : ∀ j, Spread M (F j) (Z j) n d (1001*n)
  mass : ∀ j, n^2 ≤ 4 * (F j \ Z j).ncard
  high : ∀ j H, n ≤ ((F j ∩ H) \ Z j).ncard → n-d ≤ rk M (F j ∩ H)
  full : ∀ j H, (∀ i, P i j → X i j ∈ H) → rk M (F j ∪ H) = n
  labelled : ∀ i l, P i l → ∀ j, X i l ∈ Z j
  forbidden : ∀ i j, P i j → ∀ x, c x = i → x ∈ Z j
  count : ∀ j, {i | ¬ flex M X n j i}.ncard ≤ 12*d

end Rota.Girth.Pivot
