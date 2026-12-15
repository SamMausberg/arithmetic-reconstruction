import Arithmetic.Rank.Fields.RankPrimeSchedule

/-!
A counter machine keeps publishing finite bit strings, writing each
string in reverse order. A single pulse at the first multiple of the
characteristic switches the output to the latest fully published string.
Subsequent steps emit successive digits at unit speed.
-/
namespace RankUniversal.Tape
noncomputable section
open scoped Classical

abbrev Bits := ℕ → Prop
def empty : Bits := fun _ => False
def push (b : Prop) (x : Bits) : Bits
  | 0 => b
  | i+1 => x i
def pop (x : Bits) : Bits := fun i => x (i+1)

structure Builder where
  work : Bits
  current : Bits

def start : Builder := ⟨empty,empty⟩

structure Writer (ι : Type*) where
  base : Machine ι
  ready : ∀ j, base.emit j = 1
  publish : ι
  put : ι
  digit : ι

variable {ι : Type*}

def seen (m j : ℕ) := 0 < m ∧ m ≤ j

theorem seen_step (m j : ℕ) : seen m (j+1) ↔ seen m j ∨ m ∣ j+1 := by
  unfold seen
  constructor
  · rintro ⟨hm,h⟩
    rcases lt_or_eq_of_le h with h'|h'
    · exact Or.inl ⟨hm,Nat.le_of_lt_succ h'⟩
    · exact Or.inr (h' ▸ dvd_refl _)
  · rintro (⟨hm,h⟩|h)
    · exact ⟨hm,by omega⟩
    · refine ⟨?_,Nat.le_of_dvd (Nat.succ_pos _) h⟩
      by_contra! hm
      rw [show m = 0 by omega] at h
      simp at h

namespace Writer
variable (p : Writer ι)

def schedule : Calendar.Schedule ι :=
  ⟨p.base.update,p.base.update,p.base.first,p.base.second⟩

theorem projects (m : ℕ) : p.schedule.Tracks m p.base id := by
  refine ⟨rfl,rfl,?_⟩
  intro j i
  rw [Calendar.Schedule.next]
  split <;> rfl

def flag (i : ι) (j : ℕ) := p.base.run j i ≠ 0

def advance (j : ℕ) (s : Builder) : Builder :=
  if p.flag p.publish j then ⟨empty,s.work⟩
  else if p.flag p.put j then ⟨push (p.flag p.digit j) s.work,s.current⟩
  else s

def state : ℕ → Builder
  | 0 => start
  | j+1 => p.advance j (state j)

def output (m : ℕ) : ℕ → Bits
  | 0 => empty
  | j+1 => if seen m j then pop (output m j)
      else if m ∣ j+1 then (p.state j).current else empty

def emits (m j : ℕ) := p.output m j 0

def digitAt (m j : ℕ) : ℕ := if p.emits m j then 1 else 0

theorem digit_bound (m j : ℕ) : p.digitAt m j ≤ 1 := by unfold digitAt; split <;> omega

def reward (m k : ℕ) := ∑ j ∈ Finset.range k, (p.digitAt m j:ℝ)/4^(j+1)

theorem reward_zero (m : ℕ) : p.reward m 0 = 0 := by simp [reward]

theorem reward_step (m k : ℕ) :
    p.reward m (k+1) = p.reward m k + (p.digitAt m k:ℝ)/4^(k+1) :=
  Finset.sum_range_succ _ _

theorem before (m j : ℕ) (h : ¬seen m j) : p.output m j = empty := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [seen_step] at h
    rw [output,if_neg (mt Or.inl h),if_neg (mt Or.inr h)]

theorem after {m : ℕ} (hm : 0 < m) (k i : ℕ) :
    p.output m (m+k) i = (p.state (m-1)).current (i+k) := by
  induction k generalizing i with
  | zero =>
    cases m with
    | zero => omega
    | succ m => simp [output,seen]
  | succ k ih =>
    rw [←Nat.add_assoc m k,output,if_pos (show seen m (m+k) from ⟨hm,by omega⟩),pop,ih]
    congr 1
    omega

theorem after_digit {m : ℕ} (hm : 0 < m) (k : ℕ) :
    p.emits m (m+k) ↔ (p.state (m-1)).current k :=
  by rw [emits,after p hm,zero_add]

end Writer
end
end RankUniversal.Tape
