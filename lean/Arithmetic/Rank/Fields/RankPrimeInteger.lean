import Arithmetic.Rank.Fields.RankPrimeWidths
import Arithmetic.Rank.Decidability.RankSigmaGaps

/-!
An integer potential argument. The cap on each clock level is rounded
down, then each reader level is rounded down too. The cost of a failed
constraint is strictly larger than the total rounding-error allowance.
-/
namespace RankUniversal.Calendar
open Module
noncomputable section

def clockCost (j : ℕ) := 2*j^2+4*j+1
def readCost (j : ℕ) := 4*j^2+16*j+23

theorem clock_step (j : ℕ) :
    clockCost j + 2*budget (j+1) ≤ 2*clockCost (j+1) := by
  have he : 2*clockCost (j+1) = clockCost j + 2*budget (j+1) + (4*j+5) := by
    unfold clockCost budget
    ring
  rw [he]
  exact Nat.le_add_right _ _

theorem read_step (j : ℕ) :
    clockCost j + readCost (j+1) + 2*budget j = 2*readCost j := by
  unfold clockCost budget readCost
  ring

theorem clock_cap (n δ : ℕ) (h : ℕ → ℕ) (h₀ : 2*h 0 ≤ n+2*δ)
    (hs : ∀ j, 2*h (j+1) ≤ h j+2*budget (j+1)*δ) (j : ℕ) :
    h j ≤ capacity n j + clockCost j * δ := by
  induction j with
  | zero =>
    rw [capacity,pow_one,show clockCost 0 = 1 from rfl]
    omega
  | succ j ih =>
    have hh := Nat.mul_le_mul_right δ (clock_step j)
    rw [Nat.add_mul,Nat.mul_assoc 2 (clockCost _)] at hh
    rw [capacity_step]
    have := hs j
    omega

theorem rounded {ι : Type*} (q : Machine ι) (n δ : ℕ) (h d t v : ℕ → ℕ)
    (h₀ : 2*h 0 ≤ n+2*δ) (d₀ : d 0 ≤ δ)
    (hs : ∀ j, 2*h (j+1) ≤ h j+2*budget (j+1)*δ)
    (ds : ∀ j, 2*d (j+1) ≤ d j+2*budget (j+1)*δ)
    (th : ∀ j, t j ≤ h j)
    (td : ∀ j, q.emit j = 0 → t j ≤ d j)
    (vs : ∀ j, 2*v j ≤ t j + v (j+1) + 2*budget j*δ)
    (vn : ∀ j, v j ≤ n) (j : ℕ) :
    v j ≤ width q n j + readCost j*δ := by
  have ht (k : ℕ) : t k ≤ q.emit k*capacity n k + clockCost k*δ := by
    by_cases he : q.emit k = 0
    · have hd := (td k he).trans (clock_cap 0 δ d (by omega) ds k)
      simpa [he,capacity] using hd
    · rw [show q.emit k = 1 by have := q.emit_le k; omega,one_mul]
      exact (th k).trans (clock_cap n δ h h₀ hs k)
  by_contra! hh
  have excess (i : ℕ) : width q n (j+i) + readCost (j+i)*δ + 1 ≤ v (j+i) := by
    induction i with
    | zero => simp only [Nat.add_zero]; omega
    | succ i ih =>
      have hv := vs (j+i)
      have hh' := ht (j+i)
      have he := congrArg (fun a => a*δ) (read_step (j+i))
      simp only [Nat.add_mul,Nat.mul_assoc 2 (readCost _)] at he
      have hw := width_step q n (j+i)
      rw [← Nat.add_assoc j i]
      omega
  have final (i : ℕ) : readCost (j+n+i)*δ + 2^i ≤ v (j+n+i) := by
    induction i with
    | zero => simp only [Nat.add_zero,pow_zero]; have := excess n; omega
    | succ i ih =>
      have hv := vs (j+n+i)
      have hh' := ht (j+n+i)
      rw [capacity_vanish (Nat.lt_two_pow_self (n := n)).le (by omega),mul_zero] at hh'
      have he := congrArg (fun a => a*δ) (read_step (j+n+i))
      simp only [Nat.add_mul,Nat.mul_assoc 2 (readCost _)] at he
      rw [pow_succ,← Nat.add_assoc (j+n) i]
      omega
  have hh' := final n
  have := vn (j+n+n)
  have := Nat.lt_two_pow_self (n := n)
  omega

namespace System
variable {ι κ K W : Type*} {p : Schedule ι} [Field K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] (s : System p K W)
  {m : ℕ} [CharP K m] {q : Machine κ} {f : ι → κ} (r : p.Tracks m q f)
include r

theorem integer_cap : s.v 0 ≤ width q (finrank K W) 0 + 23*s.loss :=
  rounded q (finrank K W) s.loss s.h (s.d r) s.t s.v s.h_initial (s.d_initial r)
    (fun j => (s.h_d_step r j).1) (fun j => (s.h_d_step r j).2)
    s.t_bound (s.t_zero r) s.v_step s.v_bound 0

theorem integer_bound :
    finrank K W - width q (finrank K W) 0 + s.loss ≤ s.rawCost := by
  unfold rawCost
  have := s.integer_cap r
  omega

theorem prefix_bound (hn : 0 < finrank K W) {k : ℕ} (hk : finrank K W ≤ 2^k) :
    1-q.reward k ≤ s.score := by
  have hi : (finrank K W:ℝ) ≤ width q (finrank K W) 0 + (s.rawCost:ℝ) := by
    exact_mod_cast (show finrank K W ≤ width q (finrank K W) 0 + s.rawCost by
      have := s.integer_bound r; omega)
  rw [score,le_div_iff₀ (Nat.cast_pos.mpr hn)]
  linarith only [hi,width_reward q hk]

end System
end
end RankUniversal.Calendar
