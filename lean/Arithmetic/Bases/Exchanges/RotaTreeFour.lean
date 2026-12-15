import Arithmetic.Bases.Exchanges.RotaTree

/-!
# Four-child request trees

Each request in column j has a list of cells (i,l). Given such a cell there
are many choices of a third column m and then of a fourth column m'. The
auxiliary row assigned to m varies injectively. Two forbidden rows are
excluded from the first choice. Each of the four children reserves its own
set of additional columns, disjoint from one another and from j,l,m,m'.
-/
noncomputable section
namespace Rota.Girth.Four
variable {ι : Type*}

structure Routes (ι : Type*) where
  more : ι → ι → ι → Set ι
  aux : ι → ι → ι → ι → ι
  last : ι → ι → ι → ι → Set ι

structure Fan (n : ℕ) (Flag : ι → Option ι → Prop)
    (L : ι → Option ι → Set (ι × ι)) (R : Routes ι) : Prop where
  card : ∀ j k, Flag j k → 1000002*n ≤ (L j k).ncard
  other : ∀ j k, Flag j k → ∀ i l, (i,l) ∈ L j k → l ≠ j
  disjoint : ∀ j k k', Flag j k → Flag j k' → k ≠ k' → Disjoint (L j k) (L j k')
  many : ∀ j k, Flag j k → ∀ i l, (i,l) ∈ L j k →
    n ≤ 4 * (R.more j i l).ncard
  inj : ∀ j k, Flag j k → ∀ i l, (i,l) ∈ L j k →
    Set.InjOn (R.aux j i l) (R.more j i l)
  third : ∀ j k, Flag j k → ∀ i l, (i,l) ∈ L j k →
    ∀ m ∈ R.more j i l, m ≠ j ∧ m ≠ l
  many' : ∀ j k, Flag j k → ∀ i l, (i,l) ∈ L j k →
    ∀ m ∈ R.more j i l, n ≤ 4 * (R.last j i l m).ncard
  fourth : ∀ j k, Flag j k → ∀ i l, (i,l) ∈ L j k →
    ∀ m ∈ R.more j i l, ∀ m' ∈ R.last j i l m, m' ≠ j ∧ m' ≠ l ∧ m' ≠ m

inductive Plan (Flag : ι → Option ι → Prop)
    (L : ι → Option ι → Set (ι × ι)) (R : Routes ι) : ι → Option ι → ι → ι → Set ι → Prop
  | leaf {j k r t} : ¬ Flag j k → Plan Flag L R j k r t ∅
  | branch {j k r t i l m m' A B C D} :
      Flag j k → (i,l) ∈ L j k → i ≠ r → i ≠ t →
      m ∈ R.more j i l → m' ∈ R.last j i l m →
      Plan Flag L R j (some i) r t A →
      Plan Flag L R l (some i) i (R.aux j i l m) B →
      Plan Flag L R m (some i) i i C →
      Plan Flag L R m' (some (R.aux j i l m)) (R.aux j i l m) (R.aux j i l m) D →
      Disjoint ({j,l,m,m'} : Set ι) (A ∪ B ∪ C ∪ D) →
      Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      Plan Flag L R j k r t (insert l (insert m (insert m' (A ∪ B ∪ C ∪ D))))

def Allocation (ι : Type*) [Fintype ι] : Prop :=
  ∀ (n : ℕ) (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι)) (R : Routes ι),
    Fintype.card ι = n → 100000000 ≤ n → Fan n Flag L R →
    ∀ j k r t, ∃ E : Set ι, Plan Flag L R j k r t E ∧ j ∉ E ∧ 1000*E.ncard ≤ n

end Rota.Girth.Four
