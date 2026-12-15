import Mathlib.Analysis.SpecialFunctions.Exp

/-! Numerical hypotheses for the finite high-girth argument. -/
noncomputable section
namespace Rota.Girth

def threshold (n a : ℕ) : ℝ := (1 - 7 / (a : ℝ)) * ↑(n ^ 2)

def codeSize (n p s : ℕ) : ℕ :=
  (n ^ 2 + 1) ^ (2 * ((s + p - 1) / p))

def familySize (n d p s : ℕ) : ℕ :=
  (d + 1) * n ^ 2 * codeSize n p s

structure Params (n d a b p s₀ : ℕ) (t : ℝ) : Prop where
  n_ge : 3 ≤ n
  d_pos : 0 < d
  a_ge : 1000 ≤ a
  b_pos : 0 < b
  p_pos : 0 < p
  s_pos : 0 < s₀
  t_pos : 0 < t
  big : 100 * a * d ≤ n
  reserve : a * d * p ≤ n ^ 2
  cutoff : a * s₀ ≤ (2 * a + 40) * d * n
  cutoff' : (2 * a + 40) * d * n < a * (s₀ + 1)
  room : (s₀ : ℝ) < threshold n a
  jensen : 2 * (n : ℝ) ≤ threshold n a * (1 - (s₀ : ℝ) / threshold n a) ^ (d + 1)
  outer : 2 * (n : ℝ) * Real.exp (-(n : ℝ) / (4 * a)) < 1 / 4
  small : (n : ℝ) * familySize n d p s₀ * Real.exp (-(p : ℝ) / (n * a * b : ℝ)) < 1 / 4
  large : ∀ s : ℕ, s₀ < s → s ≤ n ^ 2 →
    (n : ℝ) * ↑(n ^ 2) * familySize n d p s *
      Real.exp ((2 * Real.exp t / (b : ℝ) - t / a) * s / n) < 1 / 4

end Rota.Girth
