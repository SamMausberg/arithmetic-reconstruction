import Arithmetic.Rank.Comparisons.RankLoopCorner
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Elementary calculus of three by three block arrays. -/
namespace RankMod
open Matrix
abbrev Triple (D : Type) := D ⊕ D ⊕ D

variable {R : Type*} [Ring R] {D E Y : Type}

def line (a b c : Matrix Y D R) : Matrix Y (Triple D) R := fromCols a (fromCols b c)

def col (a b c : Matrix D Y R) : Matrix (Triple D) Y R := fromRows a (fromRows b c)

def box (a b c d e f g h i : Matrix E D R) : Matrix (Triple E) (Triple D) R :=
  col (line a b c) (line d e f) (line g h i)

variable (a b c d e f g h i : Matrix E D R)
  (p q r : Matrix Y E R) (s t u : Matrix D Y R)

omit [Ring R] in
theorem box_inl (x : E) (y : D) : box a b c d e f g h i (.inl x) (.inl y) = a x y := rfl

omit [Ring R] in
theorem line_inj {R : Type*} {a b c d e f : Matrix E D R} :
    line a b c = line d e f ↔ a = d ∧ b = e ∧ c = f := by
  refine ⟨fun he => ⟨?_,?_,?_⟩,by rintro ⟨rfl,rfl,rfl⟩; rfl⟩
  · exact Matrix.ext fun i j => Matrix.ext_iff.mpr he i (.inl j)
  · exact Matrix.ext fun i j => Matrix.ext_iff.mpr he i (.inr (.inl j))
  · exact Matrix.ext fun i j => Matrix.ext_iff.mpr he i (.inr (.inr j))

omit [Ring R] in
theorem col_inj {R : Type*} {a b c d e f : Matrix E D R} :
    col a b c = col d e f ↔ a = d ∧ b = e ∧ c = f := by
  refine ⟨fun he => ⟨?_,?_,?_⟩,by rintro ⟨rfl,rfl,rfl⟩; rfl⟩
  · exact Matrix.ext fun i j => Matrix.ext_iff.mpr he (.inl i) j
  · exact Matrix.ext fun i j => Matrix.ext_iff.mpr he (.inr (.inl i)) j
  · exact Matrix.ext fun i j => Matrix.ext_iff.mpr he (.inr (.inr i)) j

theorem box_one [DecidableEq D] :
    box (1 : Matrix D D R) 0 0 0 1 0 0 0 1 = 1 := by
  ext (x|x|x) (y|y|y) <;> simp [box,col,line,Matrix.one_apply]

theorem box_zero : box (0 : Matrix E D R) 0 0 0 0 0 0 0 0 = 0 := by
  simp [box,col,line]

theorem box_corner (a : Matrix E D R) :
    box a 0 0 0 0 0 0 0 0 = fromBlocks a 0 0 0 := by
  ext (x|x|x) (y|y|y) <;> rfl

theorem box_sub (j k l m n o p q r : Matrix E D R) :
    box a b c d e f g h i - box j k l m n o p q r =
      box (a-j) (b-k) (c-l) (d-m) (e-n) (f-o) (g-p) (h-q) (i-r) := by
  ext (x|x|x) (y|y|y) <;> rfl

variable [Fintype E] [Fintype D]

omit [Fintype D] in
theorem line_mul : line p q r * box a b c d e f g h i =
    line (p*a+(q*d+r*g)) (p*b+(q*e+r*h)) (p*c+(q*f+r*i)) := by
  ext x (y|y|y) <;> simp [box,col,line,Matrix.mul_apply,Fintype.sum_sum_type]

omit [Fintype E] in
theorem mul_col : box a b c d e f g h i * col s t u =
    col (a*s+(b*t+c*u)) (d*s+(e*t+f*u)) (g*s+(h*t+i*u)) := by
  ext (x|x|x) y <;> simp [box,col,line,Matrix.mul_apply,Fintype.sum_sum_type]

omit [Fintype D] in
theorem mul_line (L : Matrix Y E R) : L * line a b c = line (L*a) (L*b) (L*c) := by
  simp [line]

omit [Fintype E] in
theorem col_mul (T : Matrix D Y R) : col a b c * T = col (a*T) (b*T) (c*T) := by
  simp [col]

omit [Fintype E] in
theorem box_mul (j k l m n o p q r : Matrix D Y R) :
    box a b c d e f g h i * box j k l m n o p q r =
      box (a*j+(b*m+c*p)) (a*k+(b*n+c*q)) (a*l+(b*o+c*r))
          (d*j+(e*m+f*p)) (d*k+(e*n+f*q)) (d*l+(e*o+f*r))
          (g*j+(h*m+i*p)) (g*k+(h*n+i*q)) (g*l+(h*o+i*r)) := by
  change col (line a b c) (line d e f) (line g h i) * box j k l m n o p q r = _
  rw [col_mul,line_mul,line_mul,line_mul]; rfl

end RankMod
