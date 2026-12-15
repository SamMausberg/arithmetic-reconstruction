import Arithmetic.Rank.Fields.RankPrimeInverse

/-!
Suppress all pre-input factorial pulses, retaining the initial digit.
Now characteristic zero is attained and every positive characteristic
has a first additional digit at exactly p!. The two possible endpoint
behaviours can be prescribed independently of the prime spectrum.
-/
namespace RankUniversal.Calendar
open Rule Machine
noncomputable section
variable {ι κ : Type*}

def extendTable (u : ι → Rule ι) (r : Rule ι) : Option ι → Rule (Option ι)
  | none => rename some time r
  | some i => rename some time (u i)

def guardSchedule (p : Schedule ι) (y n : Rule ι) : Schedule (Option ι) :=
  ⟨extendTable p.hit y,extendTable p.miss n,some p.first,none⟩

def guardMachine (q : Machine ι) (s : Rule ι) : Machine (Option ι) :=
  ⟨extendTable q.update s,some q.first,none⟩

theorem guard_run (q : Machine ι) (s : Rule ι) (j : ℕ) :
    (guardMachine q s).run j ∘ some = q.run j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    change val j ((guardMachine q s).run j) (extendTable q.update s (some i)) = _
    rw [extendTable,rename_val,ih]
    rfl

theorem guard_bit (q : Machine ι) (s : Rule ι) (j : ℕ) :
    (guardMachine q s).run (j+1) none = val j (q.run j) s := by
  change val j ((guardMachine q s).run j) (extendTable q.update s none) = _
  rw [extendTable,rename_val,guard_run]
  rfl

theorem guard_emit (q : Machine ι) (s : Rule ι) (h : q.first = q.second) (j : ℕ) :
    (guardMachine q s).emit (j+1) =
      if val j (q.run j) s = 0 then q.emit (j+1) else 0 := by
  have he := congrFun (guard_run q s (j+1)) q.first
  change (guardMachine q s).run (j+1) (some q.first) = q.run (j+1) q.first at he
  unfold Machine.emit
  rw [show (guardMachine q s).first = some q.first from rfl,
    show (guardMachine q s).second = none from rfl,guard_bit,he,h]
  split_ifs <;> simp_all

theorem guard_tracks {p : Schedule ι} {q : Machine κ} {m : ℕ} {f : ι → κ}
    (r : p.Tracks m q f) (y n : Rule ι) (s : Rule κ)
    (h : ∀ j, val j (q.run j) s =
      val j (q.run j ∘ f) (if m ∣ j+1 then y else n)) :
    (guardSchedule p y n).Tracks m (guardMachine q s) (Option.map f) := by
  refine ⟨congrArg some r.first,rfl,?_⟩
  intro j i
  have hr : (guardMachine q s).run j ∘ some ∘ f = q.run j ∘ f :=
    funext fun k => congrFun (guard_run q s j) (f k)
  cases i with
  | none =>
    rw [Option.map_none,guard_bit,h]
    by_cases hd : m ∣ j+1 <;> simp [Schedule.next,guardSchedule,hd,extendTable,rename_val,val,
      Function.comp_assoc,hr]
  | some i =>
    rw [Option.map_some,show (guardMachine q s).run (j+1) (some (f i)) = q.run (j+1) (f i)
      from congrFun (guard_run q s (j+1)) _,r.step]
    by_cases hd : m ∣ j+1 <;> simp [Schedule.next,guardSchedule,hd,extendTable,rename_val,val,
      Function.comp_assoc,hr]

variable (b : Box Unit)

def masked := guardSchedule (program b) zero (gate one zero)
def silent := guardMachine (initial b) (gate one zero)
def maskRule (m : ℕ) : Rule (Slowed (b.RegWithInput (m-2))) :=
  gate (branch (old (b.last (m-2))) one zero) zero
def active (m : ℕ) := guardMachine (positive b m) (maskRule b m)

theorem silent_track :
    (masked b).Tracks 0 (silent b) (Option.map id) := by
  apply guard_tracks (project_zero b)
  intro j
  rw [if_neg (by simp)]
  rfl

theorem mask_val {m : ℕ} (hm : m.Prime) (j : ℕ) :
    val j ((positive b m).run j) (maskRule b m) =
      if RankClock.emit j = 1 ∧ ¬ m ∣ j+1 then 1 else 0 := by
  rw [positive,maskRule,Machine.gate_val]
  by_cases hj : RankClock.emit j = 1
  · rw [if_pos hj,val,show ((b.closed (m-2)).slow.run j) (old (b.last (m-2))) =
        (b.closed (m-2)).run (Factorial.count j) (b.last (m-2))
        from congrFun ((b.closed (m-2)).slow_old j) _,b.chain_ready]
    by_cases h : m ∣ j+1 <;> simp [← prime_event hm hj,h,hj,val]
  · simp [hj,val]

theorem active_track {m : ℕ} (hm : m.Prime) :
    (masked b).Tracks m (active b m) (Option.map (embed b (m-2))) := by
  apply guard_tracks (project b hm)
  intro j
  have hh : (positive b m).run j ∘ embed b (m-2) ∘ clock = Factorial.p.run j :=
    (b.closed (m-2)).slow_clock j
  rw [mask_val b hm]
  by_cases h : m ∣ j+1
  · simp [h,val]
  · rw [if_neg h,gate_projection j ((b.closed (m-2)).slow.run j ∘ embed b (m-2)) hh]
    simp [h,val]

end
end RankUniversal.Calendar
