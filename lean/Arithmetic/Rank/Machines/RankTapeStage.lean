import Arithmetic.Rank.Machines.RankTapeRound
import Arithmetic.Rank.Decidability.RankSigmaApproximation

/-!
A single increasing sequence of publication times suffices for all
threshold bits. The index of the last published word is nondecreasing
and unbounded even if the printer is arbitrarily slow.
-/
namespace RankUniversal.Tape.Printer
open Filter
noncomputable section

variable {b : Box (Fin 2)} {s j : ℕ} {f : ℕ → ℕ → ℕ}

def Display (f : ℕ → ℕ → ℕ) (d : ℕ) : ℕ → Bits
  | 0 => empty
  | i+1 => word (f i) d (i+1)

def Shows (b : Box (Fin 2)) (f : ℕ → ℕ → ℕ) (s j : ℕ) :=
  ∀ d ≤ 2, ((writer b d).state j).current = Display f d s

structure Boundary (b : Box (Fin 2)) (f : ℕ → ℕ → ℕ) (s j : ℕ) : Prop where
  clock : run b j = clean b s 0 s
  clear : Written b f s 0 j
  showWord : Shows b f s j

theorem initial (b : Box (Fin 2)) (f : ℕ → ℕ → ℕ) : Boundary b f 0 0 := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ => rfl⟩
  funext v
  rcases v with (_|_|_|_|_|_|_|_|_)|v <;> rfl

theorem next (hb : Calculates b f) (h : Boundary b f s j) :
    ∃ k, j < k ∧ Boundary b f (s+1) k ∧ (∀ t, j ≤ t → t < k → Shows b f s t) ∧
      run b (k-1) = full b (s+1) := by
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := stage_finish hb h.clock h.clear (zero_add _)
  refine ⟨k+1,by omega,⟨commit h₁,?_,?_⟩,?_,h₁⟩
  · intro d _
    rw [published h₁]
    rfl
  · intro d hd
    rw [published h₁]
    exact h₂ d hd
  · intro t ht ht' d hd
    exact (h₃ t ht (by omega) d hd).trans (h.showWord d hd)

def times (hb : Calculates b f) : (s : ℕ) → {j // Boundary b f s j}
  | 0 => ⟨0,initial b f⟩
  | s+1 =>
    let h := next hb (times hb s).2
    ⟨Classical.choose h,(Classical.choose_spec h).2.1⟩

variable (hb : Calculates b f)

def clock (n : ℕ) := (times hb n).1

theorem clock_zero : clock hb 0 = 0 := rfl

theorem clock_step (n : ℕ) :
    clock hb n < clock hb (n+1) ∧ ∀ t, clock hb n ≤ t → t < clock hb (n+1) → Shows b f n t := by
  have h := Classical.choose_spec (next hb (times hb n).2)
  exact ⟨h.1,h.2.2.1⟩

theorem clock_full (n : ℕ) : run b (clock hb (n+1)-1) = full b (n+1) :=
  (Classical.choose_spec (next hb (times hb n).2)).2.2.2

theorem ordered : StrictMono (clock hb) :=
  strictMono_nat_of_lt_succ (fun n => (clock_step hb n).1)

def latest (t : ℕ) := Nat.findGreatest (fun i => clock hb i ≤ t) t

theorem latest_mono : Monotone (latest hb) :=
  fun _ _ h => Nat.findGreatest_mono (fun _ hi => hi.trans h) h

theorem latest_le (t : ℕ) : latest hb t ≤ t := Nat.findGreatest_le t

theorem latest_tendsto : Tendsto (latest hb) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (clock hb n)] with t ht
  exact Nat.le_findGreatest (((ordered hb).id_le n).trans ht) ht

theorem between (t : ℕ) : clock hb (latest hb t) ≤ t ∧ t < clock hb (latest hb t+1) := by
  constructor
  · exact Nat.findGreatest_spec (P:= fun i => clock hb i ≤ t) (Nat.zero_le t) (show clock hb 0 ≤ t from Nat.zero_le _)
  · by_contra! h
    have hn : latest hb t + 1 ≤ latest hb t :=
      Nat.le_findGreatest (((ordered hb).id_le (latest hb t+1)).trans h) h
    omega

def digit (a : ℕ → ℕ) (s i : ℕ) := (a (s+1)/4^i)%4

theorem shows_latest (t : ℕ) : Shows b f (latest hb t) t :=
  (clock_step hb _).2 _ (between hb t).1 (between hb t).2

theorem digits {a : ℕ → ℕ} (ha : Primrec a) : ∃ b, Calculates b (digit a) := by
  have h : Primrec₂ (fun x : Fin 2 → ℕ => fun i => x i) := Primrec.fin_curry.mp Primrec.id
  apply Box.realizes_primrec
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp (ha.comp (Primrec.succ.comp (h.comp Primrec.id (Primrec.const 0))))
      (Box.power_four.comp (h.comp Primrec.id (Primrec.const 1)))) (Primrec.const 4)

end
end RankUniversal.Tape.Printer
