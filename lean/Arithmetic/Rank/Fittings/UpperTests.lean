import Arithmetic.Rank.Fittings.UpperCharts

/-!
The paired test vertices and both orders of all their required zero products.
Only the three stated correction identities enter these calculations.
-/

namespace RankGap.Graph922

open RankGap Vertex Letter

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

@[simp] theorem eval_plane (i j : Four) (x : V × V) :
    (plane K V i).L ((plane K V j).Q x) = if i = j then x else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, Vertex.diag]
  · rw [if_neg h, (planes K V i j h).1]

@[simp] theorem eval_spare (i : Four) (x : V × V) :
    (spare K V).L ((plane K V i).Q x) = 0 := (spare_plane K V i).1 x

@[simp] theorem eval_aux (i : Four) (x : K) :
    (plane K V i).L ((spare K V).Q x) = 0 := (spare_plane K V i).2 x

namespace Model

variable (M : Model K V)

def testQ (t : Case) : (V × V) →ₗ[K] World K V :=
  (plane K V 0).Q + (plane K V 1).Q ∘ₗ (M.g (triple t).1).toLinearMap +
    (plane K V 2).Q ∘ₗ (M.g (triple t).2.2).toLinearMap + (spare K V).Q ∘ₗ M.f t

def testL (t : Case) : World K V →ₗ[K] (V × V) :=
  (plane K V 0).L - (M.g (triple t).1).symm.toLinearMap ∘ₗ (plane K V 1).L +
    (M.g (triple t).1).symm.toLinearMap ∘ₗ (M.g (triple t).2.1).symm.toLinearMap ∘ₗ
      (plane K V 2).L + (M.h t) ∘ₗ (spare K V).L

theorem test_diag (t : Case) (x : V × V) : M.testL t (M.testQ t x) = x := by
  simpa [testQ, testL, Vertex.diag] using M.diagonal t x

def testAt (t : Case) : Vertex K (V × V) (World K V) :=
  ⟨M.testQ t, M.testL t, M.test_diag t⟩

theorem test_aux (t : Case) : (M.testAt t).zeroPair (plane K V 3) := by
  constructor <;> intro x <;> simp [testAt, testQ, testL]

theorem testX (t : Case) :
    (M.testAt t).zeroPair ((M.big .x (triple t).1).slotAt (.inr .u)) := by
  constructor
  · intro x
    rw [Chart.selector_col]
    simp [testAt, testL, big, move, negated]
  · intro x
    rw [Chart.selector_row]
    simp [testAt, testQ, big, move, negated]

theorem testY (t : Case) :
    (M.testAt t).zeroPair ((M.big .y (triple t).2.1).slotAt (.inr .u)) := by
  constructor
  · intro x
    rw [Chart.selector_col]
    simp [testAt, testL, big, move, negated]
  · intro x
    rw [Chart.selector_row]
    simpa [testAt, testQ, big, move, negated, Vertex.diag, sub_eq_add_neg] using M.rowLaw t x

theorem testZ (t : Case) :
    (M.testAt t).zeroPair ((M.big .z (triple t).2.2).slotAt (.inr .u)) := by
  constructor
  · intro x
    rw [Chart.selector_col]
    simpa [testAt, testL, big, move, negated, Vertex.diag, sub_eq_add_neg] using M.colLaw t x
  · intro x
    rw [Chart.selector_row]
    simp [testAt, testQ, big, move, negated]

@[simp] theorem swap_back (x y : V) :
    (LinearEquiv.prodComm K V V).symm (x,y) = (y,x) := rfl

theorem testFine (t : Case) (flip h : Bool) (eq : (triple t).2.1 = fineLetter flip) :
    (M.testAt t).zeroPair ((M.small flip h).slotAt (.inr .u)) := by
  constructor
  · intro x
    rw [Chart.selector_col]
    cases flip <;> cases h <;>
      simp [testAt, testL, small, move, anchor, takeHalf, part, half, target, eq,
        fineLetter, M.refEq, M.flipEq]
  · intro x
    rw [Chart.selector_row]
    have hy := congrArg (half K V h).L (M.rowLaw t x)
    cases flip <;> cases h <;>
      simpa [testAt, testQ, small, move, anchor, takeHalf, part, half, target, eq,
        fineLetter, M.refEq, M.flipEq, Vertex.diag, sub_eq_add_neg] using hy

end Model

end
end RankGap.Graph922
