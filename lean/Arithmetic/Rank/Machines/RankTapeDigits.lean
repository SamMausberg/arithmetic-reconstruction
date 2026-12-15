import Arithmetic.Rank.Machines.RankTapeStage

/-!
Numerators of three synchronized words sum to the desired quaternary
numerator. There is no bound on the time used to prepare a word.
-/
namespace RankUniversal.Tape
noncomputable section
open scoped Classical

def one (b : Prop) : ℕ := if b then 1 else 0

def number (w : Bits) : ℕ → ℕ
  | 0 => 0
  | i+1 => 4*number w i + one (w i)

theorem number_push (w : Bits) (b : Prop) (i : ℕ) :
    number (push b w) (i+1) = number w i + 4^i*one b := by
  induction i with
  | zero => simp [number,push]
  | succ i ih =>
    rw [number,ih,push,number,pow_succ]
    ring

namespace Writer

variable {ι : Type*} (p : Writer ι) {m : ℕ}

theorem before_digit (m j : ℕ) (h : ¬ seen m j) : p.digitAt m j = 0 := by
  simp [digitAt,emits,p.before m j h,empty]

theorem reward_before (m : ℕ) : p.reward m m = 0 := by
  unfold reward
  apply Finset.sum_eq_zero
  intro j hj
  have he : ¬ seen m j := fun hs => (Nat.not_le_of_lt (Finset.mem_range.mp hj)) hs.2
  simp [p.before_digit m j he]

theorem stream_digit (hm : 0 < m) (j : ℕ) :
    p.digitAt m (m+j) = one ((p.state (m-1)).current j) := by
  simp [digitAt,one,p.after_digit hm]

theorem stream_reward (hm : 0 < m) (k : ℕ) :
    p.reward m (m+k) = (number (p.state (m-1)).current k:ℝ) / (4^m*4^k) := by
  induction k with
  | zero => simp [p.reward_before,number]
  | succ k ih =>
    rw [← Nat.add_assoc,p.reward_step,ih,number,p.stream_digit hm,pow_succ,pow_add,
      pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    field_simp

end Writer

namespace Printer

theorem word_empty (g : ℕ → ℕ) (d i j : ℕ) (h : i ≤ j) :
    ¬ word g d i j := by
  induction i generalizing j with
  | zero => exact id
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact ih j (by omega)

theorem display_empty (f : ℕ → ℕ → ℕ) (d i j : ℕ) (h : i ≤ j) :
    ¬ Display f d i j := by
  cases i with
  | zero => exact id
  | succ i => exact word_empty _ _ _ _ h

theorem classes (x : ℕ) (h : x < 4) :
    one (0 < x) + one (1 < x) + one (2 < x) = x := by
  interval_cases x <;> simp [one]

theorem word_number (a : ℕ → ℕ) (s i : ℕ) :
    number (word (digit a s) 0 i) i + number (word (digit a s) 1 i) i +
      number (word (digit a s) 2 i) i = a (s+1) % 4^i := by
  induction i with
  | zero => simp [number,Nat.mod_one]
  | succ i ih =>
    simp only [word,number_push]
    have hc := classes (digit a s i) (Nat.mod_lt _ (by decide))
    rw [pow_succ,Nat.mod_mul,← ih]
    conv_rhs =>
      rhs
      rhs
      change digit a s i
      rw [← hc]
    ring

theorem display_number {a : ℕ → ℕ} (ha : ∀ i, a i < 4^i) (s : ℕ) :
    number (Display (digit a) 0 s) s + number (Display (digit a) 1 s) s +
      number (Display (digit a) 2 s) s = a s := by
  cases s with
  | zero =>
    have := ha 0
    simp [number] at *
    omega
  | succ s => exact (word_number a s (s+1)).trans (Nat.mod_eq_of_lt (ha _))

variable {a : ℕ → ℕ} {b : Box (Fin 2)} (hb : Calculates b (digit a))

def index (m : ℕ) := latest hb (m-1)

theorem index_mono : Monotone (index hb) :=
  fun _ _ h => latest_mono hb (Nat.sub_le_sub_right h 1)

theorem index_tendsto : Filter.Tendsto (index hb) Filter.atTop Filter.atTop := by
  refine (latest_tendsto hb).comp (Filter.tendsto_atTop.mpr ?_ :
    Filter.Tendsto (fun m : ℕ => m-1) Filter.atTop Filter.atTop)
  intro n
  filter_upwards [Filter.eventually_ge_atTop (n+1)] with m hm
  exact Nat.le_sub_one_of_lt hm

theorem stops (d : ℕ) (hd : d ≤ 2) (m j : ℕ) (hj : m + index hb m ≤ j) :
    (writer b d).digitAt m j = 0 := by
  by_cases hm : m = 0
  · subst m
    exact Writer.before_digit _ _ _ (by simp [seen])
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ j by omega)
    rw [Writer.stream_digit _ (by omega),shows_latest hb _ d hd]
    exact if_neg (display_empty _ _ _ _ (Nat.le_of_add_le_add_left hj))

def reward (d m : ℕ) := (writer b d).reward m (m + index hb m)

theorem zero_reward (d : ℕ) : reward hb d 0 = 0 := by
  have he : index hb 0 = 0 := Nat.eq_zero_of_le_zero (latest_le _ 0)
  rw [reward,he,Nat.zero_add,Writer.reward_zero]

theorem scaled_reward (ha : ∀ i, a i < 4^i) (m : ℕ) (hm : 0 < m) :
    (4:ℝ)^m * (reward hb 0 m + reward hb 1 m + reward hb 2 m) =
      (a (index hb m):ℝ) / 4^(index hb m) := by
  have he := shows_latest hb (m-1)
  simp only [reward,Writer.stream_reward _ hm,he 0 (by decide),he 1 (by decide),he 2 (by decide),
    ← add_div,← Nat.cast_add]
  rw [show latest hb (m-1) = index hb m from rfl,display_number ha]
  field_simp

end Printer
end
end RankUniversal.Tape
