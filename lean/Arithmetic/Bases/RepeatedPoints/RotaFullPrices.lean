import Arithmetic.Bases.RepeatedPoints.RotaFullRowBounds

/-! A single price charges either a marked point or one discarded
row. Light losses are counted only up to this threshold. -/
namespace Rota.Full.Pruning
open RowSelection
variable {n d L h k m : ℕ}

def price (n k : ℕ) := n / k^9

variable (P : Params n d L h k m)
include P

lemma klarge : 10^150 ≤ k := P.lo.trans P.Lk

lemma floor_price : n ≤ 2*k^9 * price n k := by
  have h₁ := P.cko (q := 9) (by decide)
  have h₂ := Nat.mod_add_div n (k^9)
  have h₃ := Nat.mod_lt n (pow_pos P.kpos 9)
  rw [price,mul_assoc]
  omega

lemma thin {x : ℕ} (hx : price n k * x ≤ k*n*(L*d)) : k^20*x ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ P.npos
  calc
    _ = k^20*(n*x) := by ring
    _ ≤ k^20*((2*k^9 * price n k)*x) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (floor_price P))
    _ = 2*k^29 * (price n k*x) := by ring
    _ ≤ 2*k^29 * (k*n*(L*d)) := Nat.mul_le_mul_left _ hx
    _ = n*(2*L*k^30*d) := by ring
    _ ≤ n*(k^100*d) := by
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
      calc
        _ ≤ k*k^30 := Nat.mul_le_mul_right _ (by
          have := P.clo (q:=1) (by decide)
          rw [pow_one] at this
          omega)
        _ = k^31 := by ring
        _ ≤ _ := Nat.pow_le_pow_right P.kpos (by decide)
    _ ≤ _ := Nat.mul_le_mul_left _ P.large

lemma price_small : 10^125 * price n k ≤ n := by
  apply le_trans _ (Nat.mul_div_le n (k^9))
  apply Nat.mul_le_mul_right
  exact (show 10^125 ≤ k by have := klarge P; omega).trans (Nat.le_self_pow (by decide) _)

lemma small_drop {x : ℕ} (hx : k^20*x ≤ n) : 10^125 * x ≤ m := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k^5 from Nat.mul_pos (by decide) (pow_pos P.kpos _))
  apply le_trans _ (active_lower P)
  calc
    _ = (2*10^125)*k^5*x := by ring
    _ ≤ k*k^5*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have := klarge P; omega))
    _ = k^6*x := by ring
    _ ≤ k^20*x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right P.kpos (by decide))
    _ ≤ _ := hx

lemma small_mark {x : ℕ} (hx : k^20*x ≤ n) : 10^125 * x ≤ n :=
  (small_drop P hx).trans (P.active ▸ Nat.div_le_self _ _)

lemma cutoff {a f z : ℕ} (hh : n ≤ k^2 * a) (hf : a*m ≤ 2*n*f)
    (hz : k^20*z ≤ n) : price n k + z ≤ f := by
  have h₁ : n ≤ 4*k^7*f := by
    apply Nat.le_of_mul_le_mul_left _ P.npos
    calc
      _ ≤ k^2*a * (2*k^5*m) := Nat.mul_le_mul hh (active_lower P)
      _ = 2*k^7 * (a*m) := by ring
      _ ≤ 2*k^7 * (2*n*f) := Nat.mul_le_mul_left _ hf
      _ = _ := by ring
  have h₂ : k^9 * price n k ≤ n := Nat.mul_div_le _ _
  have h₃ : k^9 * z ≤ n := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right P.kpos
    (by decide : 9 ≤ 20))).trans hz
  have h₄ : 2*(4*k^7*f) ≤ k^9*f := by
    calc
      _ = (8*k^7)*f := by ring
      _ ≤ (k*k^7)*f := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have := P.kbig; omega))
      _ = k^8*f := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right P.kpos (by decide))
  apply Nat.le_of_mul_le_mul_left _ (pow_pos P.kpos 9)
  rw [mul_add]
  omega

lemma gains {q x z : ℕ}
    (hf : x + n*z < 10^12*n*q) : (x + n*z) + (L*(n*q) + x) ≤ k*n*q := by
  have hL : 2*10^12 + L ≤ k := by
    have h := P.clo (q:=1) (by decide)
    have := P.lo
    rw [pow_one] at h
    omega
  have hh := Nat.mul_le_mul_right (n*q) hL
  rw [add_mul] at hh
  rw [mul_assoc] at hf ⊢
  omega

end Rota.Full.Pruning
