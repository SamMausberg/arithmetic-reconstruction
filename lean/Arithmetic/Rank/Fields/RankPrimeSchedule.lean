import Arithmetic.Rank.Machines.RankUniversalMachine

/-!
A finite pair of rule tables. In characteristic m, the first table
is in force at step j if m divides j+1. A separate finite program
can witness the trajectory by projecting onto the affected registers.
-/
namespace RankUniversal.Calendar

variable {ι κ : Type*}

structure Schedule (ι : Type*) where
  hit : ι → Rule ι
  miss : ι → Rule ι
  first : ι
  second : ι

namespace Schedule
variable (p : Schedule ι)

def op {R : Type*} [OfNat R 1] [Add R] [Sub R] [Mul R]
    (Z Z' H Q : R) (X B : ι → R) (i : ι) :=
  Rule.op Z Z' H X B (p.hit i) * Q + Rule.op Z Z' H X B (p.miss i) * (1-Q)

def next (m j : ℕ) (i : ι) :=
  if m ∣ j+1 then p.hit i else p.miss i

structure Tracks (m : ℕ) (q : Machine κ) (f : ι → κ) : Prop where
  first : f p.first = q.first
  second : f p.second = q.second
  step : ∀ j i, q.run (j+1) (f i) = Rule.val j (q.run j ∘ f) (p.next m j i)

end Schedule
end RankUniversal.Calendar
