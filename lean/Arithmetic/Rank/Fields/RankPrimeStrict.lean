import Arithmetic.Rank.Fields.RankPrimePolynomial
import Arithmetic.Rank.Decidability.RankStrictMonitor

/-!
The extremal all-one output is never attained. A direct potential
inequality handles even singular and malformed finite assignments.
It has strict slack whenever the common error has positive rank.
-/
namespace RankUniversal.Calendar.System
open Module
noncomputable section

def correction (j : ℕ) := 8*j^2+36*j+58

theorem correction_step (j : ℕ) :
    2*correction j = correction (j+1) + 6*budget j + 2*budget (j+1) := by
  unfold correction budget
  ring

theorem strict_numeric {n δ : ℕ} (h v : ℕ → ℕ) (hn : 0 < n)
    (h₀ : 2*h 0 ≤ n+2*δ)
    (hs : ∀ j, 2*h (j+1) ≤ h j+2*budget (j+1)*δ)
    (vs : ∀ j, 2*v j ≤ h j+v (j+1)+2*budget j*δ)
    (vn : ∀ j, v j ≤ n) :
    3*v 0 < n+72*δ := by
  have hs' (j : ℕ) :
      2*(3*v j) + 2*h (j+1) + correction (j+1)*δ ≤
      2*(2*h j + correction j*δ) + 3*v (j+1) := by
    have he := congrArg (fun a => a*δ) (correction_step j)
    simp only [Nat.add_mul,Nat.mul_assoc] at he
    have hh := hs j
    have hv := vs j
    rw [Nat.mul_assoc] at hh hv
    omega
  have bound (j : ℕ) : 3*v j ≤ 2*h j + correction j*δ := by
    by_contra! hh
    have hu (i : ℕ) : 2*h (j+i)+correction (j+i)*δ + i+1 ≤ 3*v (j+i) := by
      induction i with
      | zero => simp only [Nat.add_zero]; omega
      | succ i ih =>
        rw [← Nat.add_assoc j i]
        have := hs' (j+i)
        omega
    have := hu (3*n)
    have := vn (j+3*n)
    omega
  by_contra! he
  have hb := bound 0
  rw [show correction 0 = 58 from rfl] at hb
  have hd : δ = 0 := by omega
  subst δ
  simp only [Nat.mul_zero,add_zero] at hs vs bound
  have hu (i : ℕ) : 3*v i = 2*h i ∧ 0 < h i ∧ h i + i ≤ h 0 := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := hs i
      have := vs i
      have := bound (i+1)
      omega
  have := hu (h 0)
  omega

variable {ι κ K W : Type*} {p : Schedule ι} [Field K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] (s : System p K W)
  {m : ℕ} [CharP K m] {q : Machine κ} {f : ι → κ} (r : p.Tracks m q f)

include r in
theorem strict_score (hn : 0 < finrank K W) : 2/3 < s.score := by
  have he := strict_numeric s.h s.v hn s.h_initial (fun j => (s.h_d_step r j).1)
    (fun j => (s.v_step j).trans (by have := s.t_bound j; omega)) s.v_bound
  have hh : 2*finrank K W < 3*s.rawCost := by
    unfold rawCost
    have := s.v_bound 0
    omega
  rw [score,div_lt_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hn),mul_comm _ (3:ℝ)]
  exact_mod_cast hh

include r in
theorem strict_cost (x : ℝ) (hx : x ∈ NCPoly.costs K (Polynomial.objective p)) :
    2/3 < x := by
  obtain ⟨n,hn,X,rfl⟩ := hx
  have hs := (Polynomial.decode p (NCPoly.actions X)).strict_score r (by simpa [finrank_pi] using hn)
  rw [Polynomial.decoded_rank]
  simpa only [score,finrank_pi,Fintype.card_fin] using hs

end
end RankUniversal.Calendar.System
