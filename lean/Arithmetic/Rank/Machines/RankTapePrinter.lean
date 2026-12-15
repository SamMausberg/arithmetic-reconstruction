import Arithmetic.Rank.Machines.RankTapeWriter
import Arithmetic.Rank.Decidability.RankSigmaPrimitive

/-!
Three synchronized writers share one ordinary register machine. Two
delay registers implement the three threshold tests on a base-four
digit by copying it and subtracting one and two, respectively.
-/
namespace RankUniversal.Tape.Printer
open Rule
noncomputable section

inductive Control where
  | stage | pos | rest | wait | put | publish | small | smaller | idle
  deriving DecidableEq, Fintype

open Control
variable (b : Box (Fin 2))

abbrev Reg := Control ⊕ b.Reg
def c : Control → Reg b := Sum.inl
def sub : b.Reg → Reg b := Sum.inr
def connect : Fin 2 ⊕ b.Reg → Reg b
  | .inl i => if i = 0 then c b stage else c b pos
  | .inr r => sub b r

def act (r : Rule (Reg b)) := branch (c b publish) (branch (c b put) r zero) zero

def change : Reg b → Rule (Reg b)
  | .inl .stage => branch (c b put) (copy (c b stage))
      (branch (c b rest) (inc (c b stage)) (copy (c b stage)))
  | .inl .pos => branch (c b put) (copy (c b pos))
      (branch (c b rest) zero (inc (c b pos)))
  | .inl .rest => branch (c b put) (copy (c b rest))
      (branch (c b rest) (inc (c b stage)) (dec (c b rest)))
  | .inl .publish => branch (c b put) zero (branch (c b rest) one zero)
  | .inl .put => act b (copy (c b wait))
  | .inl .wait => act b (copy (sub b b.done))
  | .inl .small => act b (dec (sub b b.answer))
  | .inl .smaller => act b (dec (c b small))
  | .inl .idle => zero
  | .inr r => act b (rename (connect b) zero (b.change r))

def machine : Machine (Reg b) := ⟨change b,c b idle,c b idle⟩

def writer (d : ℕ) : Writer (Reg b) where
  base := machine b
  ready j := by
    apply ((machine b).emit_one j).mpr
    cases j <;> exact ⟨rfl,rfl⟩
  publish := c b publish
  put := c b put
  digit := if d = 0 then sub b b.answer else if d = 1 then c b small else c b smaller

def state (s i r pub delay go a a' : ℕ) (x : b.Reg → ℕ) : Reg b → ℕ
  | .inl .stage => s
  | .inl .pos => i
  | .inl .rest => r
  | .inl .wait => delay
  | .inl .put => go
  | .inl .publish => pub
  | .inl .small => a
  | .inl .smaller => a'
  | .inl .idle => 0
  | .inr j => x j

def clean (s i r : ℕ) := state b s i r 0 0 0 0 0 0
def full (s : ℕ) := state b s 0 s 1 0 0 0 0 0

def ask (s i : ℕ) (j : Fin 2) := if j = 0 then s else i

def run := (machine b).run

theorem feed (s i r pub delay go a a' : ℕ) (x : b.Reg → ℕ) :
    (state b s i r pub delay go a a' x) ∘ connect b = Sum.elim (ask s i) x := by
  funext v
  rcases v with j|j
  · by_cases h : j = 0 <;> simp [connect,h,c,state,ask]
  · rfl

variable {b} {s i r j delay go a a' : ℕ} {x : b.Reg → ℕ}

theorem work (h : run b j = state b s i r 0 delay 0 a a' x) :
    run b (j+1) = state b s i r 0 (x b.done) delay (x b.answer-1) (a-1)
      (b.step (ask s i) x) := by
  funext v
  change val j (run b j) (change b v) = _
  rw [h]
  rcases v with v|v
  · cases v <;> simp [change,act,c,sub,val,state]
  · simp only [change,act,c,val,state,if_true,rename_val]
    rw [feed]
    rfl

theorem reset (h : run b j = state b s i (r+1) 0 delay go a a' x) (hg : go ≠ 0) :
    run b (j+1) = clean b s (i+1) r := by
  funext v
  change val j (run b j) (change b v) = _
  rw [h]
  rcases v with (_|_|_|_|_|_|_|_|_)|v <;>
    simp [change,clean,act,c,sub,val,state,hg]

theorem end_stage (h : run b j = state b s i 0 0 delay go a a' x) (hg : go ≠ 0) :
    run b (j+1) = full b (s+1) := by
  funext v
  change val j (run b j) (change b v) = _
  rw [h]
  rcases v with (_|_|_|_|_|_|_|_|_)|v <;>
    simp [change,full,act,c,sub,val,state,hg]

theorem commit (h : run b j = full b s) :
    run b (j+1) = clean b s 0 s := by
  funext v
  change val j (run b j) (change b v) = _
  rw [h]
  rcases v with (_|_|_|_|_|_|_|_|_)|v <;>
    simp [change,clean,full,act,c,sub,val,state]

theorem put_off (h : run b j = state b s i r 0 delay 0 a a' x) (d : ℕ) :
    (writer b d).state (j+1) = (writer b d).state j := by
  have hf : ¬ (writer b d).flag (writer b d).put j := fun hf => hf (congrFun h (c b put))
  have hc : ¬ (writer b d).flag (writer b d).publish j :=
    fun hc => hc (congrFun h (c b publish))
  rw [Writer.state,Writer.advance,if_neg hc,if_neg hf]

theorem put_on (h : run b j = state b s i r 0 delay go a a' x) (hg : go ≠ 0)
    (ha : a = x b.answer - 1) (ha' : a' = x b.answer - 2)
    (d : ℕ) (hd : d ≤ 2) :
    (writer b d).state (j+1) =
      ⟨push (d < x b.answer) ((writer b d).state j).work,((writer b d).state j).current⟩ := by
  have hf : (writer b d).flag (writer b d).put j := by
    change run b j (c b put) ≠ 0
    rw [h]
    exact hg
  have hc : ¬ (writer b d).flag (writer b d).publish j :=
    fun hc => hc (congrFun h (c b publish))
  have hv : (writer b d).flag (writer b d).digit j ↔ d < x b.answer := by
    change run b j (if d = 0 then _ else if d = 1 then _ else _) ≠ 0 ↔ _
    rw [h]
    interval_cases d <;> simp [c,sub,state] <;> omega
  rw [Writer.state,Writer.advance,if_neg hc,if_pos hf,hv]

theorem published (h : run b j = full b s) (d : ℕ) :
    (writer b d).state (j+1) = ⟨empty,((writer b d).state j).work⟩ := by
  have hc : (writer b d).flag (writer b d).publish j := by
    change run b j (c b publish) ≠ 0
    rw [h]
    exact Nat.one_ne_zero
  rw [Writer.state,Writer.advance,if_pos hc]

end
end RankUniversal.Tape.Printer
