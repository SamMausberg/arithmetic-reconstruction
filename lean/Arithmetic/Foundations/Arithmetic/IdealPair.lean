import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

/- In O use the integral basis 1,s, where s^2=-5.
   In I=(2,1+s) use the integral basis 2,1+s.
   The two actions below are multiplication by the same element a+bs. -/
namespace IdealPair

abbrev Pair := ℤ × ℤ
abbrev Four := Pair × Pair

def onO (r x : Pair) : Pair :=
  (r.1*x.1-5*r.2*x.2,r.1*x.2+r.2*x.1)
def onI (r x : Pair) : Pair :=
  (r.1*x.1-r.2*(x.1+3*x.2),r.1*x.2+r.2*(2*x.1+x.2))
def includeI (x : Pair) : Pair := (2*x.1+x.2,x.2)

def forward (x : Four) : Four :=
  let ((a,b),(c,d)) := x
  ((a-b-3*d,2*b+c+d),(a+2*b+c-d,b-a+2*d))
def back (y : Four) : Four :=
  let ((a,b),(c,d)) := y
  ((-2*a-b+c-2*d,-b+c+d),(a+3*b-2*c-d,-a-d))

theorem action (r x : Pair) : includeI (onI r x) = onO r (includeI x) := by
  apply Prod.ext <;> simp [onO, onI, includeI]; ring

theorem toMatrix (x : Four) :
    (includeI (forward x).1, includeI (forward x).2) =
    (onO (2,0) x.1 + onO (1,1) x.2, onO (1,-1) x.1 + onO (2,0) x.2) := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  apply Prod.ext <;> apply Prod.ext <;> simp [forward,includeI,onO] <;> ring

theorem leftInverse (x : Four) : back (forward x) = x := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  apply Prod.ext <;> apply Prod.ext <;> simp [forward,back] <;> ring

theorem rightInverse (y : Four) : forward (back y) = y := by
  rcases y with ⟨⟨a,b⟩,⟨c,d⟩⟩
  apply Prod.ext <;> apply Prod.ext <;> simp [forward,back] <;> ring

theorem addition (x y : Four) : forward (x+y) = forward x + forward y := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases y with ⟨⟨e,f⟩,⟨g,h⟩⟩
  apply Prod.ext <;> apply Prod.ext <;> simp [forward] <;> ring

theorem linear (r : Pair) (x : Four) :
    forward (onO r x.1,onO r x.2) =
    (onI r (forward x).1,onI r (forward x).2) := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  apply Prod.ext <;> apply Prod.ext <;> simp [forward,onO,onI] <;> ring

end IdealPair
