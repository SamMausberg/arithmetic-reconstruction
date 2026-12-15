import Arithmetic.Bases.RepeatedPoints.RotaFullTemplates
import Mathlib.Algebra.Order.Floor.Ring

/-! Uniform multiplicity targets for ordinary points. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {n d L h k m a : ℕ}

/-- The free slots occur in the same positions in every region. -/
structure Port (n L h k a : ℕ) where
  q : ℕ
  x : ℝ
  y : ℝ
  qle : q ≤ 2*h
  many : 2*h ≤ 8*L * (2*h - q)
  small : k^2 * a < n → q = 0
  high : 0 < q → a * x = (n:ℝ)/k
  rest : (L:ℝ)^2 * ((a:ℝ) - L*q*((n:ℝ)/k)) ≤ 2*n
  total : (L:ℝ) * (q*x + ((2*h-q:ℕ):ℝ) * y) = 1
  lowx : 1 / ((k:ℝ)*L^3) ≤ x
  hix : x ≤ (L:ℝ)^6 / k
  lowy : 1 / ((k:ℝ)*L^3) ≤ y
  hiy : y ≤ (L:ℝ)^6 / k

namespace Port

private lemma count_choice (P : Params n d L h k m) (ha : 0 < a)
    (hu : 8*L*a+n ≤ 8*L*n) :
    ∃ q : ℕ, (0 < q → (n:ℝ) ≤ (L:ℝ)^5 * a) ∧
      ((a:ℝ)/(L:ℝ)^2) ≤ (a:ℝ) - (L:ℝ)*q*((n:ℝ)/k) ∧
      (a:ℝ) - (L:ℝ)*q*((n:ℝ)/k) ≤ 2*n/(L:ℝ)^2 := by
  have hL := P.rLp
  have hn := P.rnp
  have hk := P.rkp
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  have hu' : 8*(L:ℝ)*a + n ≤ 8*(L:ℝ)*n := by exact_mod_cast hu
  have han : (a:ℝ) ≤ n := le_of_mul_le_mul_left (a := 8*(L:ℝ))
    (by linarith only [hu',hn]) (by positivity)
  have h1 : (a:ℝ)/(L:ℝ)^2 ≤ a := by
    exact div_le_self ha0.le (one_le_pow₀ P.rL1)
  by_cases hlarge : (n:ℝ) ≤ (L:ℝ)^5 * a
  · let z := ((a:ℝ) - a / (L:ℝ)^2) / ((L:ℝ) * (n/k:ℝ))
    have h0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr h1) (by positivity)
    have hlo := (le_div_iff₀ (show (0:ℝ) < (L:ℝ) * (n/k:ℝ) by positivity)).mp
      (Nat.floor_le h0)
    have hhi := (div_lt_iff₀ (show (0:ℝ) < (L:ℝ) * (n/k:ℝ) by positivity)).mp
      (Nat.lt_floor_add_one z)
    have hunit : (L:ℝ)*(n/k:ℝ) ≤ (n:ℝ)/(L:ℝ)^2 := by
      have ht := P.rlp (q:=3) (by decide)
      field_simp
      exact ht
    refine ⟨⌊z⌋₊, fun _ ↦ hlarge, ?_, ?_⟩
    · linarith only [hlo]
    · rw [mul_div_assoc]
      linarith only [hhi,hunit,div_le_div_of_nonneg_right han (sq_nonneg (L:ℝ))]
  · refine ⟨0, fun h ↦ False.elim (by omega), by simpa, ?_⟩
    have h2 : (L:ℝ)^2 ≤ (L:ℝ)^5 := pow_le_pow_right₀ P.rL1 (by norm_num)
    simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero]
    rw [le_div_iff₀ (by positivity)]
    linarith only [not_le.mp hlarge,mul_le_mul_of_nonneg_left h2 ha0.le,hn]

set_option maxHeartbeats 800000 in
theorem exists_port (P : Params n d L h k m) (ha : 0 < a)
    (hu : 8*L*a+n ≤ 8*L*n) : Nonempty (Port n L h k a) := by
  have hL := P.rLp
  have hn := P.rnp
  have hk := P.rkp
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  obtain ⟨q,hq,hlo,hhi⟩ := count_choice P ha hu
  have hu' : 8*(L:ℝ)*a + n ≤ 8*(L:ℝ)*n := by exact_mod_cast hu
  have han : (a:ℝ) ≤ n := le_of_mul_le_mul_left (a := 8*(L:ℝ))
    (by linarith only [hu',hn]) (by positivity)
  have hlow : (0:ℝ) ≤ a - (L:ℝ)*q*((n:ℝ)/k) :=
    le_trans (by positivity) hlo
  have hqle : (L:ℝ)*q*((n:ℝ)/k) ≤ a := sub_nonneg.mp hlow
  have hnq : ((L:ℝ)*q) ≤ k := by
    have : (L:ℝ)*q*n ≤ k*(n:ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ hk] at hqle
      nlinarith only [hqle,mul_le_mul_of_nonneg_right han hk.le]
    exact le_of_mul_le_mul_right this hn
  have hqle' : q ≤ 2*h := by
    have hqk : L*q ≤ k := by exact_mod_cast hnq
    rw [← P.blocks, mul_comm 2 L, mul_assoc] at hqk
    exact Nat.le_of_mul_le_mul_left hqk P.Lpos
  let r := 2*h-q
  have kr : (L:ℝ)*(r:ℝ) = k - (L:ℝ)*q := by
    simp only [r,Nat.cast_sub hqle',Nat.cast_mul,Nat.cast_ofNat]
    linarith only [P.rblocks]
  have hmany : (k:ℝ) ≤ 8*(L:ℝ)*(L*r:ℝ) := by
    rw [kr]
    have hle : 8*(L:ℝ)*((L:ℝ)*q*((n:ℝ)/k)) + n ≤ 8*(L:ℝ)*n :=
      le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hqle (show 0 ≤ 8*(L:ℝ) by positivity)) _) hu'
    apply le_of_mul_le_mul_right _ hn
    have hv := mul_le_mul_of_nonneg_right hle hk.le
    field_simp at hv
    nlinarith only [hv]
  have hm : 2*h ≤ 8*L*r := by
    have h : k ≤ 8*L*(L*r) := by exact_mod_cast hmany
    apply Nat.le_of_mul_le_mul_left _ P.Lpos
    nlinarith only [h,P.blocks]
  have hrv : (0:ℝ) < (L:ℝ)*r := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8*(L:ℝ) by positivity) h
    linarith only [this,hmany,hk]
  have hrpos : (0:ℝ) < r := pos_of_mul_pos_right hrv hL.le
  have hqzero : k^2*a < n → q=0 := by
    intro hv
    by_contra h
    have h1 := hq (Nat.pos_of_ne_zero h)
    have h2 : (L:ℝ)^5 ≤ k^2 := (P.rlp (q:=5) (by decide)).trans
      (by simpa using pow_le_pow_right₀ P.rk1 (show 1 ≤ 2 by decide))
    have h3 : (k:ℝ)^2*a < n := by exact_mod_cast hv
    linarith only [h1,mul_le_mul_of_nonneg_right h2 ha0.le,h3]
  let x := if q = 0 then 1/(k:ℝ) else (n:ℝ)/k/a
  let y := ((a:ℝ)-(L:ℝ)*q*((n:ℝ)/k)) / ((a:ℝ)*((L:ℝ)*r))
  have high : 0 < q → a*x = (n:ℝ)/k := by
    intro h
    rw [show x = _ from if_neg h.ne']
    field_simp
  refine ⟨q,x,y,hqle',hm,hqzero,high,?_,?_,?_,?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)] at hhi
    rwa [mul_comm]
  · change (L:ℝ)*(q*x+(r:ℝ)*y) = 1
    have he : (a:ℝ)*(L*q*x) = (L:ℝ)*q*((n:ℝ)/k) := by
      by_cases hz : q = 0
      · simp [hz]
      rw [← high (Nat.pos_of_ne_zero hz)]
      ring
    have hy : y * ((a:ℝ)*((L:ℝ)*r)) = (a:ℝ)-(L:ℝ)*q*((n:ℝ)/k) :=
      div_mul_cancel₀ _ (mul_pos ha0 hrv).ne'
    apply mul_left_cancel₀ ha0.ne'
    linarith only [hy,he]
  · refine le_trans ?_ (show 1/(k:ℝ) ≤ x from ?_)
    · exact one_div_le_one_div_of_le hk
        (le_mul_of_one_le_right hk.le (one_le_pow₀ P.rL1))
    dsimp [x]
    split
    · exact le_rfl
    field_simp
    linarith only [han]
  · dsimp [x]
    split
    · exact div_le_div_of_nonneg_right (one_le_pow₀ P.rL1) hk.le
    rename_i hz
    have h1 := hq (Nat.pos_of_ne_zero hz)
    have h2 := pow_le_pow_right₀ P.rL1 (show 5 ≤ 6 by decide)
    field_simp
    nlinarith only [h1,mul_le_mul_of_nonneg_right h2 ha0.le]
  · dsimp [y]
    have hu1 : (L:ℝ)*r ≤ k := by rw [kr]; exact sub_le_self _ (by positivity)
    refine le_trans ?_ (div_le_div_of_nonneg_right hlo (mul_nonneg ha0.le hrv.le))
    field_simp
    nlinarith only [hu1,mul_le_mul_of_nonneg_right P.rL1 hrpos.le]
  · dsimp [y]
    have h1 : (a:ℝ)-(L:ℝ)*q*((n:ℝ)/k) ≤ a := sub_le_self _ (by positivity)
    refine (div_le_div_of_nonneg_right h1 (mul_nonneg ha0.le hrv.le)).trans ?_
    have h2 : 8*(L:ℝ) ≤ (L:ℝ)^6 := by
      have h3 := pow_le_pow_right₀ P.rL1 (show 2 ≤ 6 by decide)
      nlinarith only [h3,P.rL]
    field_simp
    nlinarith only [hmany,mul_le_mul_of_nonneg_right h2 hrv.le]

end Port
end Rota.Full
