import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Two independent splits of the same rectangle

The circle is parametrized by two unit vectors. The horizontal
split gives the support function of the first truncated disk.
Interchanging coordinates gives the other split.
-/

namespace Arc22

noncomputable section

theorem cut {a b w h : ℝ} (unit : a^2+b^2 = 1)
    (ha : 0 ≤ a) (hb : 0 < b) (hh : 0 ≤ h) (available : a*h ≤ b*w) :
    ∃ t, 0 ≤ t ∧ t ≤ w ∧
      Real.sqrt (h^2 + t^2) + (w-t)*a = a*w+b*h := by
  refine ⟨a*h/b, by positivity, (div_le_iff₀ hb).mpr (by linarith), ?_⟩
  have eq : h^2 + (a*h/b)^2 = (h/b)^2 := by
    field_simp
    nlinarith [congrArg (fun x : ℝ => x*h^2) unit]
  rw [eq, Real.sqrt_sq (by positivity)]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x*h) unit]

theorem midpoint {a b c d w h z : ℝ} (p : a^2+b^2 = 1)
    (q : c^2+d^2 = 1) (hlen : z*w = a+c) (vlen : z*h = b+d)
    (norm : w^2+h^2 = 1) (pos : 0 < z) :
    a*w+b*h = z/2 ∧ c*w+d*h = z/2 ∧
      (a-c)^2 + (b-d)^2 = 4-z^2 := by
  have diff : a*w+b*h = c*w+d*h := by
    apply mul_left_cancel₀ pos.ne'
    linear_combination (a-c)*hlen + (b-d)*vlen + p - q
  have both : z = (a*w+b*h)+(c*w+d*h) := by
    linear_combination w*hlen + h*vlen - z*norm
  refine ⟨by linarith, by linarith, ?_⟩
  linear_combination 2*p + 2*q + (z*w+a+c)*hlen + (z*h+b+d)*vlen - z^2*norm

/-- At the common direction the sum of the two price bounds
forces a loss of at most one bit. -/
theorem one_bit {u v z m D : ℝ} (pos : 0 < D)
    (left : u ≤ (z/2-1)*m/D) (right : v ≤ (z/2-1)*m/D)
    (add : (1:ℝ) ≤ 2^u + 2^v) : m*(1-z/2) ≤ D := by
  by_contra! bad
  have h : (z/2-1)*m/D < -1 := (div_lt_iff₀ pos).mpr (by nlinarith)
  have bound (x : ℝ) (hx : x < -1) : (2:ℝ)^x < 1/2 := by
    have hi := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num) hx
    norm_num at hi
    linarith
  linarith [bound _ (lt_of_le_of_lt left h), bound _ (lt_of_le_of_lt right h)]

end
end Arc22
