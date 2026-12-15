import Arithmetic.Arrangements.Curves.ElmCurve
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Distinct doubles of (3,5) by a two-adic calculation. -/
noncomputable section
namespace Elm.Mordell
local instance model (K : Type) [Field K] [CharZero K] : Cubic K :=
  ⟨0,-2,two_ne_zero,by norm_num⟩
def mark (K : Type) [Field K] [CharZero K] : Dot K :=
  ⟨3,5,by norm_num [c₁,c₀,model]⟩
def T (K : Type) [Field K] [CharZero K] := (mark K).pt

open WeierstrassCurve.Affine
local notation "v₂" => padicValRat 2

theorem lower {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (h : v₂ x < v₂ y) :
    x+y ≠ 0 ∧ v₂ (x+y) = v₂ x := by
  have hne : x+y ≠ 0 := by
    intro e
    have hm : x = -y := eq_neg_of_add_eq_zero_left e
    rw [hm,show v₂ (-y) = v₂ y from padicValRat.neg _] at h
    exact lt_irrefl _ h
  exact ⟨hne,padicValRat.add_eq_of_lt hne hx hy h⟩

theorem step (p : Dot ℚ) (hx : p.x ≠ 0) (h : v₂ p.x ≤ 0) :
    ∃ q : Dot ℚ, p.pt+p.pt = q.pt ∧ q.x ≠ 0 ∧ v₂ q.x = v₂ p.x-2 := by
  have h₂ : v₂ 2 = 1 := by simpa using (padicValRat.self (by decide : 1 < 2))
  have h₄ : v₂ 4 = 2 := by
    rw [show (4:ℚ)=2^2 by norm_num,padicValRat.pow (by norm_num : (2:ℚ) ≠ 0), h₂]; norm_num
  have h₁₆ : v₂ 16 = 4 := by
    rw [show (16:ℚ)=2^4 by norm_num,padicValRat.pow (by norm_num : (2:ℚ) ≠ 0), h₂]; norm_num
  obtain ⟨he,hv⟩ := lower (pow_ne_zero 3 hx) (by norm_num : (-2:ℚ) ≠ 0)
    (by rw [padicValRat.pow hx,padicValRat.neg,h₂]; omega)
  have ep : p.y^2 = p.x^3 - 2 := by simpa [c₁,c₀,model,sub_eq_add_neg] using p.h
  rw [← sub_eq_add_neg,←ep] at he hv
  have hy : p.y ≠ 0 := fun h0 => he (by rw [h0]; norm_num)
  obtain ⟨hn,hw⟩ := lower (pow_ne_zero 4 hx) (mul_ne_zero (by norm_num : (16:ℚ) ≠ 0) hx)
    (by rw [padicValRat.pow hx,padicValRat.mul (by norm_num : (16:ℚ) ≠ 0) hx,h₁₆]; omega)
  have hne : p.pt+p.pt ≠ 0 := by
    have e : p.y ≠ (E ℚ).negY p.x p.y := by simp [E,negY]; intro h'; exact hy (by linarith)
    rw [Dot.pt,Point.add_self_of_Y_ne e]
    exact Point.some_ne_zero _
  obtain ⟨q,hh⟩ := coords _ hne
  have hd := mul_ne_zero (by norm_num : (4:ℚ) ≠ 0) he
  have tw : twice p.x = p.x ^ 4 + 16*p.x := by simp only [twice,c₁,c₀,model]; ring
  refine ⟨q,hh.symm,?_,?_⟩
  · rw [double p q hy hh.symm,tw]
    exact div_ne_zero hn hd
  rw [double p q hy hh.symm,tw,padicValRat.div hn hd,hw,padicValRat.mul (by norm_num) he,
    h₄,hv,padicValRat.pow hx,padicValRat.pow hx]
  omega

theorem orbit (n : ℕ) : ∃ p : Dot ℚ, p.pt = (2^n : ℕ) • T ℚ ∧ p.x ≠ 0 ∧
    v₂ p.x = -2*(n:ℤ) := by
  induction n with
  | zero =>
    refine ⟨mark ℚ,by rw [pow_zero,one_smul]; rfl,by norm_num [mark],?_⟩
    have he : v₂ ((3:ℕ):ℚ) = 0 := by
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
      rfl
    simpa [mark] using he
  | succ n ih =>
    obtain ⟨p,hp,hx,hv⟩ := ih
    obtain ⟨q,he,hn,hq⟩ := step p hx (by omega)
    exact ⟨q,by rw [←he,hp,←add_smul,pow_succ,mul_two],hn,by omega⟩

theorem unbounded : ¬IsOfFinAddOrder (T ℚ) := by
  intro h
  let f (n : ℕ) := (2^n : ℕ) • T ℚ
  have hi : Function.Injective f := by
    intro n m he
    obtain ⟨p,hp,_,hpv⟩ := orbit n
    obtain ⟨q,hq,_,hqv⟩ := orbit m
    have ee := ((pt_eq p q).mp (hp.trans (he.trans hq.symm))).1
    rw [ee] at hpv
    omega
  have hf : (Set.range f).Finite :=
    h.finite_multiples.subset (by rintro _ ⟨n,rfl⟩; exact ⟨2^n,rfl⟩)
  exact Set.infinite_range_of_injective hi hf

end Elm.Mordell
