import Arithmetic.Rank.Machines.RankCellsOracle

/-!
A one-sided approximation. The first divergent answer of two successive
bounded oracles can only replace a failure by a success. A final base-four
digit 3 both preserves the exact denominator and pays for all later digits.
-/
namespace RankUniversal.Cells
open Filter Search Primrec
open scoped Topology
noncomputable section

namespace Stream

def num (s : Stream) : ℕ → ℕ
  | 0 => 0
  | k+1 => 4*num s k + s.emit k

theorem num_bound (s : Stream) (k : ℕ) : 3*s.num k + 1 ≤ 4^k := by
  induction k with
  | zero => simp [num]
  | succ k ih => rw [num,pow_succ]; have := s.emit_le k; omega

theorem reward_eq (s : Stream) (k : ℕ) : s.reward k = (s.num k:ℝ)/4^k := by
  induction k with
  | zero => simp [num,reward_zero]
  | succ k ih =>
    rw [reward_step,ih,num,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    field_simp

end Stream

theorem pulse_step (t e i : ℕ)
    (h : Search.pair (trial t) e i = Search.pair (trial (t+1)) e i) :
    pulse (trial (t+1)) e i < pulse (trial t) e i ∨
      pulse (trial (t+1)) e i = pulse (trial t) e i ∧
      Search.pair (trial t) e (i+1) = Search.pair (trial (t+1)) e (i+1) := by
  let z := Search.pair (trial (t+1)) e i
  let x := ask e z.1 z.2
  simp only [pulse,Search.pair,advance,h]
  by_cases h₀ : trial t x = 0
  · have h₁ := trial_mono t x h₀
    unfold x z at *
    simp [h₀,h₁]
  · by_cases h₁ : trial (t+1) x = 0 <;>
      unfold x z at * <;> simp [h₀,h₁]

theorem num_step (t e k : ℕ) :
    (stream (trial (t+1)) e).num k < (stream (trial t) e).num k ∨
      (stream (trial (t+1)) e).num k = (stream (trial t) e).num k ∧
      Search.pair (trial t) e (Factorial.count k) =
        Search.pair (trial (t+1)) e (Factorial.count k) := by
  induction k with
  | zero => exact Or.inr ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Stream.num,Stream.num]
    rcases ih with h|⟨h,he⟩
    · have := (stream (trial (t+1)) e).emit_le k
      left
      omega
    · by_cases hp : RankClock.emit k = 1
      · have h' := pulse_step t e (Factorial.count k) he
        rw [h,Factorial.count,hp]
        simp only [stream,hp,one_mul,add_lt_add_iff_left,add_right_inj]
        exact h'
      · have hz : RankClock.emit k = 0 := by have := RankClock.emit_le k; omega
        rw [h]
        exact Or.inr ⟨by simp [stream,hz],by simpa [Factorial.count,hz] using he⟩

theorem num_falls (t e k : ℕ) :
    (stream (trial (t+1)) e).num k ≤ (stream (trial t) e).num k :=
  (num_step t e k).elim (fun h => h.le) (fun h => h.1.le)

def digitWord (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => 4*(stream (trial t) e).num t + 3

def partialValue (e t : ℕ) := (digitWord e t:ℝ)/4^t

theorem word_lt (e t : ℕ) : digitWord e t < 4^t := by
  cases t with
  | zero => simp [digitWord]
  | succ t =>
    rw [digitWord,pow_succ]
    have := (stream (trial t) e).num_bound t
    omega

theorem word_odd (e t : ℕ) : digitWord e (t+1) % 2 = 1 := by rw [digitWord]; omega

theorem smaller (e t : ℕ) : digitWord e (t+1+1) < 4*digitWord e (t+1) := by
  rw [digitWord,digitWord,Stream.num]
  have := num_falls t e t
  have := (stream (trial (t+1)) e).emit_le t
  omega

theorem strict (e : ℕ) : StrictAnti (fun t => partialValue e (t+1)) := by
  apply strictAnti_nat_of_succ_lt
  intro t
  rw [partialValue,partialValue,pow_succ _ (t+1),← div_div]
  have he : (digitWord e (t+1+1):ℝ) < 4*digitWord e (t+1) := by exact_mod_cast smaller e t
  field_simp
  linarith only [he]

theorem partial_eq (e t : ℕ) :
    partialValue e (t+1) = (stream (trial t) e).reward t + 3/4^(t+1) := by
  rw [partialValue,digitWord,Stream.reward_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_ofNat,pow_succ]
  field_simp

theorem value_gap (e t : ℕ) :
    (stream (trial t) e).reward t ≤ partialValue e (t+1) ∧
    partialValue e (t+1) ≤ (stream (trial t) e).reward t + 1/4^t := by
  rw [partial_eq,pow_succ]
  exact ⟨le_add_of_nonneg_right (by positivity),add_le_add_left
    (by field_simp; norm_num) _⟩

theorem convergence (e : ℕ) : Tendsto (partialValue e) atTop (𝓝 (limit e)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨k,hk⟩ := ((tendsto_order.mp Tape.rate).2 (limit e-y)
      (by linarith only [hy])).exists
    filter_upwards [eventually_ge_atTop k,reward_agree e k] with t ht he
    have hu := ((stream (trial t) e).reward_mono ht).trans (value_gap e t).1
    rw [he] at hu
    have hl := ((stream oracle e).error_bound k).2
    have hh : (1:ℝ)/(3*4^k) ≤ 1/4^k :=
      one_div_le_one_div_of_le (by positivity) (by linarith [show (0:ℝ) < 4^k by positivity])
    unfold limit at *
    linarith only [hk,hu,hl,hh]
  · intro y hy
    obtain ⟨k,hk⟩ := ((tendsto_order.mp Tape.rate).2 ((y-limit e)/2)
      (by linarith only [hy])).exists
    filter_upwards [eventually_ge_atTop k,reward_agree e k] with t ht he
    have hu := (value_gap e t).2
    have hh := ((stream (trial t) e).reward_mono le_rfl).trans
      ((((stream (trial t) e).error_bound t).1).trans ((stream (trial t) e).error_bound k).2)
    rw [he] at hh
    have hl := ((stream oracle e).error_bound k).1
    have h₁ : (1:ℝ)/(3*4^k) ≤ 1/4^k :=
      one_div_le_one_div_of_le (by positivity) (by linarith [show (0:ℝ) < 4^k by positivity])
    have h₂ : (1:ℝ)/4^t ≤ 1/4^k :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ht)
    unfold limit at *
    linarith only [hk,hu,hl,hh,h₁,h₂]

end
end RankUniversal.Cells
