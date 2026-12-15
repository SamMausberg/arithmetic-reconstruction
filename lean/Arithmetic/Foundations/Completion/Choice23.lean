import Arithmetic.Foundations.Circuits.Parity22

/-! The first nonzero binomial coefficient in the one-test criterion.
The same cutoff controls the inverse series used in the upper bound. -/
namespace Choice23
variable {p : ℕ} [Fact p.Prime]

theorem translated (u a m j : ℕ) (small : j < p ^ a) :
    (m + p ^ a * u).choose j ≡ m.choose j [MOD p] := by
  have hp := (Fact.out : Nat.Prime p).pos
  induction a generalizing m j with
  | zero =>
    have h : j = 0 := by simpa using small
    simp [h, Nat.ModEq]
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    apply (Choose.choose_modEq_choose_mod_mul_choose_div_nat).trans
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp]
    have h : j / p < p ^ a := (Nat.div_lt_iff_lt_mul hp).mpr (by
      rw [← pow_succ]
      exact small)
    exact ((Nat.ModEq.refl _).mul (ih _ _ h)).trans
      Choose.choose_modEq_choose_mod_mul_choose_div_nat.symm

theorem first (u a s : ℕ) (unit : ¬ p ∣ u) :
    (∀ j, 0 < j → j ≤ s → p ∣ (p ^ a * u).choose j) ↔ s < p ^ a := by
  have hp := (Fact.out : Nat.Prime p).pos
  have ha : 0 < p ^ a := pow_pos hp _
  constructor
  · intro h
    by_contra! le
    apply unit
    have d := Parity22.digit (p ^ a * u) a (p := p)
    rw [Nat.mul_div_cancel_left _ ha] at d
    exact Nat.modEq_zero_iff_dvd.mp (d.symm.trans (Nat.modEq_zero_iff_dvd.mpr (h _ ha le)))
  · intro hs j hj hjs
    have d := translated u a 0 j (hjs.trans_lt hs)
    rw [zero_add, Nat.choose_eq_zero_of_lt hj] at d
    exact Nat.modEq_zero_iff_dvd.mp d

theorem inverse (u a s : ℕ) (unit : ¬ p ∣ u) :
    (∀ j, 0 < j → j ≤ s → p ∣ (p ^ a * u + j - 1).choose j) ↔ s < p ^ a := by
  have hp := (Fact.out : Nat.Prime p).pos
  have ha : 0 < p ^ a := pow_pos hp _
  constructor
  · intro h
    by_contra! le
    apply unit
    have d := Parity22.digit (p ^ a * u + p ^ a - 1) a (p := p)
    have ee : p ^ a * u + p ^ a - 1 = p ^ a - 1 + p ^ a * u := by omega
    rw [ee, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (Nat.sub_lt ha Nat.one_pos),
      zero_add, ← ee] at d
    exact Nat.modEq_zero_iff_dvd.mp (d.symm.trans (Nat.modEq_zero_iff_dvd.mpr (h _ ha le)))
  · intro hs j hj hjs
    have d := translated u a (j-1) j (hjs.trans_lt hs)
    rw [Nat.choose_eq_zero_of_lt (Nat.sub_lt hj Nat.one_pos)] at d
    rw [show p ^ a * u + j - 1 = j - 1 + p ^ a * u by omega]
    exact Nat.modEq_zero_iff_dvd.mp d

end Choice23
