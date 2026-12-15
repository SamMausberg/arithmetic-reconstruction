import Arithmetic.Rank.Machines.RankTapePointers
import Mathlib.Tactic.DeriveFintype

/-!
A circuit of fixed width over the same endomorphism ring, evaluated on
each time level. Only the program's three writer flags, the date bit,
and one latch govern the routing. Its data path never branches on a
stored digit.
-/
namespace RankUniversal.Tape
open Module LinearMap
noncomputable section
open scoped Classical

inductive Port where
  | link | bit | root | work | current | out | fired
  deriving DecidableEq, Fintype

namespace Pointers
variable {R : Type*}

def get (s : Pointers R) : Port → R
  | .link => s.link
  | .bit => s.bit
  | .root => s.root
  | .work => s.work
  | .current => s.current
  | .out => s.out
  | .fired => s.fired

def load (X : Port → R) : Pointers R :=
  ⟨X .link,X .bit,X .root,X .work,X .current,X .out,X .fired⟩

@[simp] theorem get_load (X : Port → R) (i : Port) : (load X).get i = X i :=
  by cases i <;> rfl

@[simp] theorem load_get (s : Pointers R) : load s.get = s := rfl

variable [OfNat R 0] [OfNat R 1] [Mul R] [Sub R] [Add R]

def init : Pointers R := ⟨1,0,1,1,1,1,0⟩

def mux (a y n : R) := y*a + n*(1-a)

def route (s : Pointers R) (U J Q publish put digit : R) : Pointers R :=
  let E := U*J
  ⟨s.work*E, J*digit, s.root*E,
   mux publish (s.root*E) (mux put J (s.work*E)),
   mux publish (s.work*E) (s.current*E),
   mux s.fired (s.link*(s.out*E)) (mux Q (s.current*E) (s.root*E)),
   mux s.fired J (J*Q)⟩

variable {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W]
  (s : Pointers (End K W)) (p : Writer ι)
  {x : W} {m j : ℕ}

theorem init_iff :
    (∀ i, s.get i x = (init.get i : End K W) x) ↔ s.Initial x := by
  constructor
  · intro h
    exact ⟨h .link,h .bit,h .root,h .work,h .current,h .out,h .fired⟩
  · intro h i
    cases i
    · exact h.link
    · exact h.bit
    · exact h.root
    · exact h.work
    · exact h.current
    · exact h.out
    · exact h.fired

theorem mux_apply (a u v : End K W) {h : Prop} (ha : a x = pick h x) :
    mux a u v x = if h then u x else v x := by
  rw [mux,add_apply,End.mul_apply,End.mul_apply,sub_apply,End.one_apply,ha]
  by_cases h' : h <;> simp [pick,h']

theorem pick_map (f : End K W) (h : Prop) : f (pick h x) = pick h (f x) := by
  by_cases h' : h <;> simp [pick,h']

theorem step_iff (U J Q A B C : End K W)
    (hq : Q x = pick (m ∣ j+1) x) (ha : A x = pick (p.flag p.publish j) x)
    (hb : B x = pick (p.flag p.put j) x) (hc : C x = pick (p.flag p.digit j) x)
    (hd : s.fired x = pick (seen m j) x) :
    (∀ i, s.get i (J x) = (s.route U J Q A B C).get i x) ↔
    s.Step p m j (U (J x)) (J x) := by
  have hl : mux s.fired J (J*Q) x = pick (seen m (j+1)) (J x) := by
    rw [mux_apply _ _ _ hd,End.mul_apply,hq,pick_map,seen_step]
    by_cases he : seen m j <;> simp [he,pick]
  constructor
  · intro h
    refine ⟨h .link,?_,h .root,?_,?_,?_,?_⟩
    · have hh := h .bit
      simpa only [route,get,End.mul_apply,hc,pick_map] using hh
    · simpa only [route,get,mux_apply _ _ _ ha,mux_apply _ _ _ hb,End.mul_apply] using h .work
    · simpa only [route,get,mux_apply _ _ _ ha,End.mul_apply] using h .current
    · simpa only [route,get,mux_apply _ _ _ hd,mux_apply _ _ _ hq,End.mul_apply] using h .out
    · exact (h .fired).trans hl
  · intro h i
    cases i
    · exact h.link
    · simpa only [route,get,End.mul_apply,hc,pick_map] using h.bit
    · exact h.root
    · simpa only [route,get,mux_apply _ _ _ ha,mux_apply _ _ _ hb,End.mul_apply] using h.work
    · simpa only [route,get,mux_apply _ _ _ ha,End.mul_apply] using h.current
    · simpa only [route,get,mux_apply _ _ _ hd,mux_apply _ _ _ hq,End.mul_apply] using h.out
    · exact h.fired.trans hl.symm

end Pointers
end
end RankUniversal.Tape
