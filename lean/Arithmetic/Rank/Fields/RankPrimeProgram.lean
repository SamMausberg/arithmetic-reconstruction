import Arithmetic.Rank.Fields.RankPrimeEvent

/-!
A single schedule, with no characteristic-dependent data. In positive
characteristic p it reproduces the slowed unary loader on input p-2.
In characteristic zero the loaded registers stay at zero.
-/
namespace RankUniversal.Calendar
open Rule Machine
noncomputable section
variable (b : Box Unit)

abbrev Cells := Option b.Reg

def pins : Unit ⊕ b.Reg → Cells b := Sum.elim (fun _ => none) some

def write (ready : Bool) : Cells b → Rule (Cells b)
  | none => if ready then .copy none else .time
  | some r => if ready then Rule.rename (pins b) .zero (b.change r) else .zero

def model (ready : Bool) : Machine (Cells b) :=
  ⟨write b ready,some b.answer,some b.answer⟩

def program : Schedule (Slowed (Cells b)) :=
  ⟨(model b true).slowStep,(model b false).slowStep,flag,flag⟩

def embed (e : ℕ) : Slowed (Cells b) → Slowed (Box.RegWithInput b e)
  | .inl i => .inl i
  | .inr (.inl i) => .inr (.inl (.inr i))
  | .inr (.inr h) => .inr (.inr h)

theorem write_project {j m : ℕ} (hm : Nat.Prime m) (hj : RankClock.emit j = 1)
    (i : Cells b) :
    Rule.val (Factorial.count j) ((b.closed (m-2)).run (Factorial.count j))
      ((b.closed (m-2)).update (.inr i)) =
    Rule.val (Factorial.count j)
      (((b.closed (m-2)).run (Factorial.count j)) ∘ Sum.inr)
      (write b (decide (m ∣ j+1)) i) := by
  have he : b.wire (m-2) = Sum.inr ∘ pins b := by
    funext i
    cases i <;> rfl
  change Rule.val _ _ (b.load (m-2) (.inr i)) = _
  cases i <;> rw [Box.load,Rule.val,b.chain_ready] <;>
    by_cases h : m ∣ j+1 <;> simp [← prime_event hm hj,h,write,Rule.rename_val,he] <;> rfl

theorem project {m : ℕ} (hm : Nat.Prime m) :
    (program b).Tracks m (b.closed (m-2)).slow (embed b (m-2)) := by
  refine ⟨rfl,rfl,?_⟩
  intro j i
  let e := m-2
  let q := b.closed e
  let v := q.slow.run j ∘ embed b e
  have h : v ∘ clock = Factorial.p.run j := q.slow_clock j
  have hv : v ∘ old = q.run (Factorial.count j) ∘ Sum.inr := by
    funext i
    exact congrFun (q.slow_old j) (.inr i)
  have ht : v timer = Factorial.count j := q.slow_time j
  let t := decide (m ∣ j+1)
  have hs : (program b).next m j i = (model b t).slowStep i := by
    by_cases hj : m ∣ j+1 <;> simp [Schedule.next,hj,t] <;> rfl
  rw [hs]
  change Rule.val j (q.slow.run j) (q.slowStep (embed b e i)) =
      Rule.val j v ((model b t).slowStep i)
  rcases i with u|(i|(_|_))
  · rw [embed,slowStep,slowStep,rename_val,rename_val,q.slow_clock,h]; rfl
  · rw [embed,slowStep,slowStep,q.gate_val,gate_projection _ _ h]
    split
    next hj =>
      rw [rename_val,val,q.slow_time,q.slow_old,rename_val,val,ht,hv]
      exact write_project b hm hj i
    · rfl
  · rw [embed,slowStep,slowStep,q.gate_val,gate_projection _ _ h]
    split <;> rfl
  · rw [embed,slowStep,slowStep,q.gate_val,gate_projection _ _ h]
    split <;> rfl

theorem project_zero : (program b).Tracks 0 (model b false).slow id := by
  refine ⟨rfl,rfl,?_⟩
  intro j i
  rw [Schedule.next,if_neg (by simp)]
  rfl

theorem zero_emit (j : ℕ) : (model b false).emit j = 1 := by
  rw [Machine.emit_one]
  cases j <;> exact ⟨rfl,rfl⟩

theorem zero_infinite : ¬ (model b false).Quiet := by
  rintro ⟨k,hk⟩
  have h := hk _ (le_refl k)
  rw [zero_emit] at h
  contradiction

end
end RankUniversal.Calendar
