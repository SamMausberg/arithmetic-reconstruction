import Arithmetic.Bases.RankFour.JunoLogic

/-! These three trace replays prove the finite part of the bridge theorem.
The traces can be regenerated with juno_bridge.py. Each step is an application
of binary resolution checked by the Lean kernel. -/

namespace Rota.Juno.Logic
open Rota.Resolution

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem unaligned {f : Vals} (h : ¬ Aligned f) :
    Clause f (bit (q 0 3) ||| bit (q 1 4) ||| bit (q 2 5) |||
      bit (q 0 6) ||| bit (q 1 7) ||| bit (q 2 8)) 0 := by
  intro hp _
  apply h
  intro r i
  apply hp
  simp only [cell, Nat.zero_mod, Nat.mul_zero, Nat.zero_add]
  have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hr with hr|hr <;> rcases hi with hi|hi|hi <;> rw [hr,hi] <;> decide

theorem forced_two {f : Vals} (t : Facts f) (s : Normal f)
    (g : AllGood f) (e : Aligned f) : f (own 1 0) ∨ f (own 2 0) := by
  apply Classical.byContradiction
  intro bad
  have h₁ : Clause f 0 (bit (own 1 0)) := neg (fun h ↦ bad (Or.inl h))
  have h₂ : Clause f 0 (bit (own 2 0)) := neg (fun h ↦ bad (Or.inr h))
  kernel_resolution f using [t.c0,t.c1,t.c2,t.c3,t.c4,t.c5,t.c6,t.c7,t.c8,
    s.c9,s.c10,s.c11,s.c12,c13 g,c14 e,h₁,h₂] from "Traces/juno_two.res"

theorem forced_good {f : Vals} (t : Facts f) (s : Normal f) : f (good 0) := by
  apply Classical.byContradiction
  intro bad
  kernel_resolution f using [t.c0,t.c1,t.c2,t.c3,t.c4,t.c5,t.c6,t.c7,t.c8,
    s.c9,s.c10,s.c11,s.c12,neg bad] from "Traces/juno_good.res"

theorem forced_align {f : Vals} (t : Facts f) (s : Normal f)
    (g : AllGood f) : Aligned f := by
  apply Classical.byContradiction
  intro bad
  kernel_resolution f using [t.c0,t.c1,t.c2,t.c3,t.c4,t.c5,t.c6,t.c7,t.c8,
    s.c9,s.c10,s.c11,s.c12,c13 g,unaligned bad] from "Traces/juno_align.res"

end Rota.Juno.Logic
