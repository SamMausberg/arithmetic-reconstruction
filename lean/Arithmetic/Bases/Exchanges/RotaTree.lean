import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi

/-!
# Static request trees

The vertex `(j,k)` is a request in column `j`. A nonempty request reserves
a donor column `l` and may call on two disjoint subplans. Every column other
than the initial column is reserved at most once in the whole tree.
-/
noncomputable section
namespace Rota.Girth
variable {ι : Type*}

/-- Each enabled request has a large list of cells from other columns.
Within a fixed source column the lists are disjoint. -/
structure Fan (n : ℕ) (Flag : ι → Option ι → Prop)
    (L : ι → Option ι → Set (ι × ι)) : Prop where
  card : ∀ j k, Flag j k → (L j k).ncard = 1000*n
  other : ∀ j k, Flag j k → ∀ i l, (i,l) ∈ L j k → l ≠ j
  disjoint : ∀ j k k', Flag j k → Flag j k' → k ≠ k' → Disjoint (L j k) (L j k')

/-- A footprint lists all reserved columns, excluding the caller's own column. -/
inductive Plan (Flag : ι → Option ι → Prop)
    (L : ι → Option ι → Set (ι × ι)) : ι → Option ι → Set ι → Prop
  | leaf {j k} : ¬ Flag j k → Plan Flag L j k ∅
  | branch {j k i l A B} :
      Flag j k → (i,l) ∈ L j k →
      Plan Flag L j (some i) A → Plan Flag L l (some i) B →
      l ∉ A → j ∉ A → l ∉ B → j ∉ B → Disjoint A B →
      Plan Flag L j k (insert l (A ∪ B))

def Allocation (ι : Type*) [Fintype ι] : Prop :=
  ∀ (n : ℕ) (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι)),
    Fintype.card ι = n → 100000 ≤ n → Fan n Flag L →
    ∀ j k, ∃ E : Set ι, Plan Flag L j k E ∧ j ∉ E ∧ 1000*E.ncard ≤ n

end Rota.Girth
