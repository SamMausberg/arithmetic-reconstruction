import Arithmetic.Bases.LabelledGirth.RotaGirthScale

/-! Accounting for the number of possible hyperplanes. -/
noncomputable section
open Real
namespace Rota.Girth

def charge (s p : ℕ) : ℕ := (s+p-1)/p

lemma charge_mul (s p : ℕ) : (charge s p : ℝ) * p ≤ s + (p : ℝ) := by
  exact_mod_cast (Nat.div_mul_le_self (s+p-1) p).trans (Nat.sub_le (s+p) 1)

lemma family_exp {n d : ℕ} {a x y : ℝ} (w : Scale n d a x y) (s p : ℕ) :
    (n : ℝ) * ↑(n^2) * familySize n d p s ≤ exp ((6 + 6*(charge s p : ℝ))*x) := by
  have hn := w.ample.1
  have hn0 : 0 < n := by exact_mod_cast (w.n_pos)
  have hd : d+1 ≤ n := by exact_mod_cast w.ample.2
  have hn2 : n^2 + 1 ≤ n^3 := by
    have h : 5 ≤ n := by exact_mod_cast hn
    have : 1 ≤ n^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (n^2) h]
  have hh : n*n^2*familySize n d p s ≤ n^(6+6*charge s p) := by
    change n*n^2*((d+1)*n^2*(n^2+1)^(2*charge s p)) ≤ _
    calc _ ≤ n*n^2*(n*n^2*(n^3)^(2*charge s p)) := by gcongr
         _ = _ := by rw [pow_add,show 6*charge s p = 3*(2*charge s p) by ring,pow_mul]; ring
  have hr : exp ((6 + 6*(charge s p : ℝ))*x) = ↑(n^(6+6*charge s p)) := by
    rw [Nat.cast_pow, ← w.hn, ← exp_nat_mul]
    push_cast
    rfl
  rw [hr]
  exact_mod_cast hh

lemma family_exp_small {n d : ℕ} {a x y : ℝ} (w : Scale n d a x y) (s p : ℕ) :
    (n : ℝ) * familySize n d p s ≤ exp ((6 + 6*(charge s p : ℝ))*x) := by
  apply le_trans _ (family_exp w s p)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : (1 : ℝ) ≤ ↑(n^2) := by
    push_cast
    nlinarith [w.ample.1]
  exact le_mul_of_one_le_right (by positivity) h

end Rota.Girth
