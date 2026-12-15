import Arithmetic.Bases.RankFour.MFourRules
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic

/-! Unit clauses for the two marked splittings and the forbidden whole assignments. -/
noncomputable section
open Set
namespace Rota.FourSlots
open Delta Resolution

def upperPair (s : Shape) (j : Fin 4) : ℕ × ℕ :=
  if j = 0 then (0,1)
  else if j = 1 then (2,3)
  else match s with
  | .same => if j = 2 then (0,1) else (2,3)
  | .opposite => if j = 2 then (2,3) else (0,1)
  | .crossed => if j = 2 then (0,2) else (1,3)

def perm (a b c : ℕ) : Equiv.Perm (Fin 4) :=
  (Equiv.swap 2 (f4 c)).trans ((Equiv.swap 1 (f4 b)).trans (Equiv.swap 0 (f4 a)))

variable {α : Type*}

lemma marked {Q : Fin 4 → Rank α} {x : Fin 4 → α} {s : Shape}
    (h : Mark Q x s) (j : Fin 4) :
    Q j {x (f4 (upperPair s j).1), x (f4 (upperPair s j).2)} = 2 := by
  cases s <;> obtain ⟨ha,hb,hc,hd⟩ := h <;> fin_cases j <;>
    first | exact ha | exact hb | exact hc | exact hd

namespace Table
variable (T : Table α)

lemma unit (s t : Shape) (hx : Mark T.Q T.x s) (hy : Mark T.Q T.y t) (r j : ℕ) :
    let u := upperPair (if r%2 = 0 then s else t) (f4 j)
    Clause T.v (bit (edge j (pos r u.1) (pos r u.2))) 0 := by
  intro u
  apply single
  rw [T.v_edge,T.at_pos,T.at_pos]
  unfold u row
  split
  · exact marked hx _
  exact marked hy _

def forbidden (x y : Equiv.Perm (Fin 4)) : ℕ :=
  bit (edge 0 (pos 0 (x 0)) (pos 1 (y 0))) |||
  bit (edge 1 (pos 0 (x 1)) (pos 1 (y 1))) |||
  bit (edge 2 (pos 0 (x 2)) (pos 1 (y 2))) |||
  bit (edge 3 (pos 0 (x 3)) (pos 1 (y 3)))

lemma avoid_perm (h : ¬ Solves T.Q (range T.x) (range T.y)) (x y : Equiv.Perm (Fin 4)) :
    Clause T.v 0 (forbidden x y) := by
  intro _ hn
  apply h
  refine ⟨T.x ∘ x,T.y ∘ y, x.surjective.range_comp T.x, y.surjective.range_comp T.y,?_⟩
  intro j
  have hv := (T.v_edge j (pos 0 (x j)) (pos 1 (y j))).mp
    (hn (edge j (pos 0 (x j)) (pos 1 (y j))) (by
      fin_cases j <;> simp [forbidden,Nat.testBit_or,Fin.reduceFinMk]))
  rw [T.at_pos,T.at_pos] at hv
  have eq (z : Fin 4) : f4 z = z := Fin.ext (Nat.mod_eq_of_lt z.isLt)
  rw [eq,eq,eq] at hv
  exact hv

lemma avoid (h : ¬ Solves T.Q (range T.x) (range T.y)) (a b c d e f : ℕ) :
    Clause T.v 0 (forbidden (perm a b c) (perm d e f)) :=
  T.avoid_perm h _ _

end Table
end Rota.FourSlots
