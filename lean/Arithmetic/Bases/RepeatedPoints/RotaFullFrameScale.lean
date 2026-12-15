import Arithmetic.Bases.RepeatedPoints.RotaFullDef

/-! Numerical estimates for the fixed part of a column block. -/
noncomputable section
namespace Rota.Full.Freeze

def reserve (b v : ℕ) := b / v^4
def budget (b v : ℕ) := b / (100*v)

structure Scale (n b v : ℕ) : Prop where
  large : 10^8 ≤ v
  big : v^20*n ≤ b^2
  width : b ≤ n
  pos : 0 < b

namespace Scale
variable {n b v : ℕ} (s : Scale n b v)

private lemma exp_bound {m : ℕ} (hm : 16 ≤ m) : m^4 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^4 by decide)
    calc
      _ = (8*(m+1))^4 := (mul_pow _ _ _).symm
      _ ≤ (9*m)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 9^4 * m^4 := mul_pow _ _ _
      _ ≤ (8^4*2) * m^4 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring

include s

lemma vpos : 0 < v := lt_of_lt_of_le (by decide) s.large

lemma base_bound : v^20 ≤ b := by
  refine Nat.le_of_mul_le_mul_right ?_ s.pos
  exact (Nat.mul_le_mul_left _ s.width).trans (s.big.trans_eq (sq b))

lemma square : v^2 ≤ b :=
  (Nat.pow_le_pow_right s.vpos (by decide : 2 ≤ 20)).trans s.base_bound

lemma unit_le : 100 * v ≤ b := by
  have h := s.large
  calc
    _ ≤ v*v := Nat.mul_le_mul_right v (by omega)
    _ = v^2 := (sq v).symm
    _ ≤ b := s.square

lemma budget_pos : 0 < budget b v := by
  rw [budget,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) s.vpos)]
  simpa using s.unit_le

lemma upper : b ≤ 200 * v * budget b v := by
  have hh := s.budget_pos
  have ht := Nat.lt_mul_div_succ b (show 0 < 100*v from Nat.mul_pos (by decide) s.vpos)
  calc
    _ ≤ 100*v * (budget b v + 1) := ht.le
    _ ≤ 100*v * (budget b v + budget b v) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

lemma lower : 10000 * budget b v ≤ b := by
  have hv := s.large
  exact (Nat.mul_le_mul_right (budget b v) (show 10000 ≤ 100*v by omega)).trans
    (Nat.mul_div_le b (100*v))

lemma private_le {d : ℕ} (hd : v^2*d ≤ b) : d ≤ budget b v := by
  rw [budget,Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) s.vpos),Nat.mul_comm d]
  refine le_trans (Nat.mul_le_mul_right d ?_) hd
  rw [sq]
  exact Nat.mul_le_mul_right _ (by have := s.large; omega)

lemma palette {t : ℕ} (ht : b ≤ v*t) : 100 * budget b v ≤ t := by
  apply Nat.le_of_mul_le_mul_left _ s.vpos
  rw [show v * (100 * budget b v) = 100*v * budget b v by ring]
  exact (Nat.mul_div_le _ _).trans ht

lemma buffer : 4 * reserve b v ≤ budget b v := by
  have hv := s.large
  apply s.private_le
  have h : 4*v^2 ≤ v^4 := by
    rw [show v^4 = v^2 * v^2 by ring]
    exact Nat.mul_le_mul_right _ (le_trans (by omega : 4 ≤ v)
      (by simpa using Nat.pow_le_pow_right s.vpos (by decide : 1 ≤ 2)))
  rw [show v^2 * (4 * reserve b v) = 4*v^2 * reserve b v by ring]
  exact (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le _ _)

lemma buffer_width : 4 * reserve b v ≤ b := by
  have := s.buffer
  have := s.lower
  omega

lemma buffer_mean : 2*reserve b v + 1 ≤ budget b v := by
  have := s.budget_pos
  have := s.buffer
  omega

lemma aggregate : 2 * b * reserve b v ≤ budget b v * budget b v := by
  let h := budget b v
  have hv : 80000 ≤ v^2 := by
    have := Nat.pow_le_pow_left s.large 2
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < v^4 from Nat.pow_pos s.vpos)
  calc
    _ = 2 * (b * (v^4 * reserve b v)) := by ring
    _ ≤ 2 * ((200*v*h) * (200*v*h)) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul s.upper ((Nat.mul_div_le _ _).trans s.upper))
    _ = (80000*v^2) * (h*h) := by ring
    _ ≤ (v^2*v^2) * (h*h) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv)
    _ = _ := by unfold h; ring

lemma spare {t d : ℕ} (ht : b ≤ v*t)
    (hd : d ≤ budget b v ∨ (10^6*d ≤ b ∧ b ≤ 2*t)) :
    2*(t/1000) + 7*budget b v + d + budget b v < t := by
  have := s.palette ht
  have := s.budget_pos
  omega

lemma scarce : 200 * (2*(b/1000) + 7*budget b v) ≤ b := by
  have := s.lower
  omega

lemma palette_size {t : ℕ} (ht : b ≤ v*t) : 10^8 ≤ t := by
  have h : v ≤ t := Nat.le_of_mul_le_mul_left
    ((sq v).symm.le.trans (s.square.trans ht)) s.vpos
  exact s.large.trans h

lemma mean {t d : ℕ} (ht : b ≤ v*t) (hd : 10^6*d ≤ b*t) :
    2*d + b ≤ b*(t/1000) := by
  have hh := s.palette_size ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 10^6 by decide)
  calc
    _ = 2*(10^6*d) + 10^6*b := by ring
    _ ≤ 2*(b*t) + 10^6*b := Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _
    _ = b*(2*t+10^6) := by ring
    _ ≤ b*(10^6*(t/1000)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

lemma allowance {m : ℕ} (hm : b ≤ 2000*v*m) :
    (n+1)*b^2 < 2^m := by
  have hn : 0 < n := lt_of_lt_of_le s.pos s.width
  have hv : 2*2000^4 < v^16 := by
    have := Nat.pow_le_pow_left s.large 2
    have := Nat.pow_le_pow_right s.vpos (by decide : 2 ≤ 16)
    omega
  have hh : 2*(2000*v)^4 < v^20 := by
    rw [mul_pow,← mul_assoc,show v^20 = v^16 * v^4 by ring]
    exact Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos s.vpos)
  have h₀ : 16 ≤ m := by
    have h : b ≤ v * (2000*m) := hm.trans_eq (by ring)
    have := s.palette_size h
    omega
  refine lt_of_lt_of_le ?_ (exp_bound h₀)
  apply Nat.lt_of_mul_lt_mul_left (a := (2000*v)^4)
  calc
    _ ≤ (2000*v)^4 * (2*n*b^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = (2*(2000*v)^4)*n*b^2 := by ring
    _ < v^20*n*b^2 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hh hn)
        (Nat.pow_pos s.pos)
    _ ≤ b^2*b^2 := Nat.mul_le_mul_right _ s.big
    _ = b^4 := by ring
    _ ≤ (2000*v*m)^4 := Nat.pow_le_pow_left hm _
    _ = _ := mul_pow _ _ _

lemma allowance_palette {t : ℕ} (ht : b ≤ v*t) :
    (n+1)*b^2 < 2^(t/1000) := by
  have := s.palette_size ht
  apply s.allowance
  calc
    _ ≤ v*t := ht
    _ ≤ v*(2000*(t/1000)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

lemma allowance_budget : (n+1)*b^2 < 2^(budget b v) :=
  s.allowance (s.upper.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

end Scale
end Rota.Full.Freeze
