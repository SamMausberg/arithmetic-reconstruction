import Arithmetic.Rank.Machines.RankTapeWriter

/-!
A finite history of stacks, represented by seven linear maps on the
same ambient space as the clock. A push writes to the new clock vector
itself. Readout follows a previously stored pointer with one multiplication.
There are no stack-dependent branch tests in the control program.
-/
namespace RankUniversal.Tape
open Module LinearMap
noncomputable section
open scoped Classical

structure Pointers (R : Type*) where
  link : R
  bit : R
  root : R
  work : R
  current : R
  out : R
  fired : R

variable {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W]
  (s : Pointers (End K W)) (p : Writer ι)
  {x y : W}

def pick (b : Prop) (x : W) := if b then x else 0

namespace Pointers

def Stores (z x : W) (w : Bits) : Prop :=
  ∀ i : ℕ, ((s.link^i) z = 0 → x = 0) ∧
    s.bit ((s.link^i) z) = pick (w i) ((s.link^i) z)

theorem Stores.sound {s : Pointers (End K W)} {z : W} {w : Bits}
    (h : s.Stores z x w) (hx : x = 0 → y = 0) : s.Stores z y w :=
  fun i => ⟨hx ∘ (h i).1,(h i).2⟩

theorem Stores.drop {s : Pointers (End K W)} {z : W} {w : Bits}
    (h : s.Stores z x w) : s.Stores (s.link z) x (pop w) := by
  intro i
  simpa only [pop,pow_succ,End.mul_apply] using h (i+1)

theorem write {w : Bits} {b : Prop} (h : s.Stores (s.link y) y w)
    (hb : s.bit y = pick b y) : s.Stores y y (push b w) := by
  rintro (_|i)
  · simpa only [pow_zero,End.one_apply,push,true_and,imp_self] using hb
  · simpa only [push,pow_succ,End.mul_apply] using h i

theorem neutral (hp : s.link x = x) (ht : s.bit x = 0) :
    s.Stores x x empty := by
  have he (i : ℕ) : (s.link^i) x = x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,End.mul_apply,hp,ih]
  intro i
  simp [he,ht,pick,empty]

structure Correct (m j : ℕ) (x : W) : Prop where
  empty : s.Stores (s.root x) x Tape.empty
  first : s.Stores (s.work x) x (p.state j).work
  second : s.Stores (s.current x) x (p.state j).current
  output : s.Stores (s.out x) x (p.output m j)
  seen : s.fired x = pick (Tape.seen m j) x

structure Initial (x : W) : Prop where
  link : s.link x = x
  bit : s.bit x = 0
  root : s.root x = x
  work : s.work x = x
  current : s.current x = x
  out : s.out x = x
  fired : s.fired x = 0

theorem begin_correct {m : ℕ} (h : s.Initial x) : s.Correct p m 0 x := by
  have hz := s.neutral h.link h.bit
  refine ⟨?_,?_,?_,?_,?_⟩
  · rwa [h.root]
  · rw [h.work]; exact hz
  · rw [h.current]; exact hz
  · rw [h.out]; exact hz
  · simp [h.fired,pick,seen]; omega

structure Step (m j : ℕ) (x y : W) : Prop where
  link : s.link y = s.work x
  bit : s.bit y = pick (p.flag p.digit j) y
  root : s.root y = s.root x
  work : s.work y = if p.flag p.publish j then s.root x
    else if p.flag p.put j then y else s.work x
  current : s.current y = if p.flag p.publish j then s.work x else s.current x
  out : s.out y = if Tape.seen m j then s.link (s.out x)
    else if m ∣ j+1 then s.current x else s.root x
  fired : s.fired y = pick (Tape.seen m (j+1)) y

theorem advance {m j : ℕ} (h : s.Correct p m j x) (hi : x = 0 → y = 0)
    (hs : s.Step p m j x y) : s.Correct p m (j+1) y := by
  have he := h.empty.sound hi
  have hw := h.first.sound hi
  have hc := h.second.sound hi
  have ho := h.output.sound hi
  refine ⟨hs.root.symm ▸ he,?_,?_,?_,hs.fired⟩
  · rw [hs.work,Writer.state,Writer.advance]
    split
    · exact he
    · split
      · exact s.write (by rwa [hs.link]) hs.bit
      · exact hw
  · rw [hs.current,Writer.state,Writer.advance]
    split
    · exact hw
    · split <;> exact hc
  · rw [hs.out,Writer.output]
    split
    · exact ho.drop
    · split
      · exact hc
      · exact he

theorem correct_zero {m j : ℕ} (h : s.Correct p m j x)
    (he : ¬p.emits m j) (ht : s.bit (s.out x) = s.out x) : x = 0 := by
  obtain ⟨hi,hb⟩ := h.output 0
  simp only [pow_zero,End.one_apply,ht,pick,if_neg (show ¬p.output m j 0 from he)] at hi hb
  exact hi hb

theorem correct_one {m j : ℕ} (h : s.Correct p m j x)
    (he : p.emits m j) : s.bit (s.out x) = s.out x := by
  simpa only [pow_zero,End.one_apply,pick,if_pos (show p.output m j 0 from he)] using
    (h.output 0).2

end Pointers
end
end RankUniversal.Tape
