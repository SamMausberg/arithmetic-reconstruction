import Arithmetic.Bases.RepeatedPoints.RotaFullPrices

/-! Quantitative margins for the retained pools and large cuts. -/
namespace Rota.Full.Pruning
open RowSelection

variable {n d L h k m : ℕ}
variable (P : Params n d L h k m)
include P

lemma room {a b u : ℕ} (hu : k^20 * u ≤ n) (ha : n ≤ 10^121 * a)
    (hb : a ≤ b + u + price n k) : n ≤ 10^122 * b := by
  have := small_mark P hu
  have := price_small P
  omega

lemma low_enough {z u v x : ℕ} (hu : k^20 * u ≤ n) (hv : L * v ≤ 2*n)
    (hx : k^20 * x ≤ n)
    (hz : m*n ≤ (4*10^120) * (z + (m * (u + v + price n k) + x * n))) :
    n^2 ≤ k^7 * z := by
  have hv' : 10^125 * v ≤ n := by
    have h := (Nat.mul_le_mul_right v (show 2*10^125 ≤ L by have := P.lo; omega)).trans hv
    omega
  have he : 10^125 * (u + v + price n k) ≤ 3*n := by
    have := small_mark P hu
    have := price_small P
    omega
  have he' := Nat.mul_le_mul_left m he
  have hd := Nat.mul_le_mul_right n (small_drop P hx)
  rw [mul_left_comm, mul_left_comm m 3] at he'
  rw [mul_assoc] at hd
  have hm : m*n ≤ (8*10^120)*z := by omega
  calc
    _ ≤ (2*k^5*m)*n := by rw [sq]; exact Nat.mul_le_mul_right _ (active_lower P)
    _ = 2*k^5*(m*n) := by ring
    _ ≤ 2*k^5*((8*10^120)*z) := Nat.mul_le_mul_left _ hm
    _ = (16*10^120) * k^5 * z := by ring
    _ ≤ k * k^5 * z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by have := klarge P; omega))
    _ = k^6 * z := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right P.kpos (by decide))

lemma low_price {z r : ℕ} (hz : n^2 ≤ k^7 * z) (hr : r ≤ d) :
    2 * (5*10^11*n) * r ≤ z := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos P.kpos 7)
  apply le_trans _ hz
  calc
    _ = n*((10^12 * k^7)*r) := by ring
    _ ≤ n*(k^100*d) := by
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ hr)
      calc
        _ ≤ k*k^7 := Nat.mul_le_mul_right _ (by have := klarge P; omega)
        _ = k^8 := by ring
        _ ≤ _ := Nat.pow_le_pow_right P.kpos (by decide)
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_left _ P.large

lemma change_price {x : ℕ} (hx : x ≤ L*(d+d)) : k^20*x ≤ n := by
  apply le_trans _ P.large
  calc
    _ ≤ k^20*(L*(d+d)) := Nat.mul_le_mul_left _ hx
    _ = 2*L*k^20*d := by ring
    _ ≤ k*k^20*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by
      have := P.clo (q:=1) (by decide); rw [pow_one] at this; omega))
    _ = k^21*d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right P.kpos (by decide))

end Rota.Full.Pruning
