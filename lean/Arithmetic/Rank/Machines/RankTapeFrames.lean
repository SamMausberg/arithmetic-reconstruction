import Arithmetic.Rank.Machines.RankTapeLayers

/-!
On each time layer construct the persistent work list and the committed
list before the output list. The link operator is therefore available
when defining the output list, even at a read position unrelated to the
current clock layer.
-/
namespace RankUniversal.Tape.Exact
open Module
noncomputable section
open scoped Classical

namespace Frames
variable {ι W K : Type*} [Field K] [AddCommGroup W] [Module K W]
  (p : Writer ι) (m : ℕ) (U : End K W)

def gate (b : Prop) : End K W := if b then 1 else 0
theorem gate_apply (b : Prop) (x : W) : gate (K:=K) b x = pick b x := by
  by_cases h : b <;> simp [gate,h,pick]

def root : ℕ → End K W
  | 0 => 1
  | j+1 => root j * U

def work : ℕ → End K W
  | 0 => 1
  | j+1 => if p.flag p.publish j then root U j * U
      else if p.flag p.put j then 1 else work j * U

def current : ℕ → End K W
  | 0 => 1
  | j+1 => if p.flag p.publish j then work p U j * U else current j * U

def link : ℕ → End K W
  | 0 => 1
  | j+1 => work p U j * U

def bit : ℕ → End K W
  | 0 => 0
  | j+1 => gate (p.flag p.digit j)

def out (L : End K W) : ℕ → End K W
  | 0 => 1
  | j+1 => if seen m j then L * (out L j * U)
      else if m ∣ j+1 then current p U j * U else root U j * U

end Frames

variable {ι I K : Type*} [Field K] {m k : ℕ} {p : Writer ι}
  (l : Layout p.base k I) (t : Tag K k) [CharP K m]

open Frames

def pointers (m : ℕ) [CharP K m] : Pointers (End K (I → K)) :=
  let U := left (model l t m)
  let L := glue l (link p U)
  ⟨L,glue l (bit p),glue l (root U),glue l (work p U),
   glue l (current p U),glue l (out p m U L),glue l (fun j => gate (seen m j))⟩

theorem starts {x : I → K} (hx : active l (some 0) x) :
    (pointers l t m).Initial x := by
  constructor <;>
    simp only [pointers,glue_active l _ hx,link,root,work,bit,current,out,gate_apply,
      End.one_apply,LinearMap.zero_apply]
  rw [pick,if_neg (show ¬ seen m 0 by unfold seen; omega)]

theorem step {x : I → K} {j : ℕ} (hx : active l (some j) x) :
    let s := model l t m
    (pointers l t m).Step p m j (left s (right s x)) (right s x) := by
  have hy := right_active (m:=m) l t hx
  have hz := left_active l t hy
  constructor <;>
    simp only [pointers,glue_active l _ hy,glue_active l _ hz,link,bit,root,work,current,
      out,gate_apply,End.mul_apply]
  all_goals split_ifs <;> rfl

theorem correct_route {x : I → K} {j : ℕ} (hx : active l (some j) x) :
    let s := model l t m
    let u := pointers l t m
    ∀ i, u.get i (right s x) = (route s u).get i x := by
  have hq : (model l t m).Q x = pick (m ∣ j+1) x := by
    change RankClock.diag (Calendar.event K m ∘ l.a) x = _
    rw [on_active l hx]
    by_cases h : m ∣ j+1 <;> simp [Calendar.event,pick,h]
  have hf (i : ι) : (1-(model l t m).B i) x = pick (p.flag i j) x := by
    rw [LinearMap.sub_apply,End.one_apply]
    change x - RankClock.diag (Tag.bit p.base i ∘ l.a) x = _
    rw [on_active l hx]
    by_cases h : p.base.run j i = 0 <;> simp [Tag.bit,pick,h,Writer.flag]
  have hl : (pointers l t m).fired x = pick (seen m j) x := by
    simp only [pointers,glue_active l _ hx,gate_apply]
  exact ((pointers l t m).step_iff p _ _ _ _ _ _ hq (hf p.publish) (hf p.put)
    (hf p.digit) hl).mpr (step l t hx)

theorem inactive_route {x : I → K} (hx : active l none x) :
    let s := model l t m
    let u := pointers l t m
    ∀ i, u.get i (right s x) = (route s u).get i x := by
  let s := model l t m
  let u := pointers l t m
  have hq : s.Q x = 0 := by
    change RankClock.diag (Calendar.event K m ∘ l.a) x = 0
    rw [on_active l hx]
    simp [Calendar.event]
  have hf (i : ι) : (1-s.B i) x = 0 := by
    rw [LinearMap.sub_apply,End.one_apply]
    change x - RankClock.diag (Tag.bit p.base i ∘ l.a) x = 0
    rw [on_active l hx]
    simp [Tag.bit]
  have hl : u.fired x = 0 := by simp only [u,pointers,glue_none l _ hx]
  have hr : right s x = 0 := right_none l t hx
  change ∀ i, u.get i (right s x) = (route s u).get i x
  intro i
  cases i <;> simp only [route,Pointers.route,Pointers.mux,Pointers.get,LinearMap.add_apply,
    End.mul_apply,LinearMap.sub_apply,End.one_apply,hq,hl,hf,hr,map_zero,add_zero,sub_zero]

def core [Fintype I] (m : ℕ) [CharP K m] : Core (model l t m) where
  E := ⊤
  u := pointers l t m
  init x _ := ((pointers l t m).init_iff).mpr (starts l t (initial_active l t x))
  step x _ i := by
    rw [← Finset.univ_sum_single x,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    have ha := active_single l a (x a)
    cases h : l.a a with
    | none =>
      rw [h] at ha
      exact inactive_route l t ha i
    | some j =>
      rw [h] at ha
      exact correct_route l t ha i

end
end RankUniversal.Tape.Exact
