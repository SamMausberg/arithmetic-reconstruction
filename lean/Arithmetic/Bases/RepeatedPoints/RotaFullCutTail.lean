import Arithmetic.Bases.RepeatedPoints.RotaFullLabel

/-! The cut estimate needs an exponentially small failure probability because
its family of tests is larger than polynomial. A label outside a cut has
probability at least 1/(2k) of being flagged at the prescribed block.
For a fixed number z of labels outside, we may sum the error over as many as
n^(20 ⌊z/w⌋) tests with w = ⌊n/k⁸⌋. -/

noncomputable section
open scoped Classical
open Set Rota.Girth
namespace Rota.Full.Pick

variable {J Ω : Type*} [Fintype J] [Fintype Ω]
    {n d L h k m w z : ℕ}

def cutError (k z : ℕ) : ℝ :=
  2 * Real.exp (-((z:ℝ)/(4*k))^2 / (8*(z+1)))

lemma flag_tail (μ : J → Law Ω) (S : Set J) (f : J → Ω → Prop)
    (hk : 0 < k) (hs : 0 < S.ncard)
    (hf : ∀ j ∈ S, 1/(2*(k:ℝ)) ≤ (μ j).prob (f j)) :
    (Law.indep μ).prob (fun g ↦ ¬ S.ncard ≤ 4*k*{j ∈ S | f j (g j)}.ncard)
      ≤ cutError k S.ncard := by
  have ht := indep_tail μ S.toFinset (fun j x ↦ bit (f j x)) (S.ncard/(4*(k:ℝ)))
    (fun _ _ _ ↦ ⟨bit_nonneg _,bit_le_one _⟩) (by positivity)
  rw [← Set.ncard_eq_toFinset_card'] at ht
  refine le_trans ((Law.indep μ).prob_mono ?_) ht
  intro g hg
  have hh : (({j ∈ S | f j (g j)}.ncard:ℝ)) < S.ncard/(4*(k:ℝ)) := by
    rw [lt_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast not_le.mp hg
  have hm : (S.ncard:ℝ)*(1/(2*(k:ℝ))) ≤ ∑ j ∈ S.toFinset, (μ j).prob (f j) := by
    rw [Set.ncard_eq_toFinset_card', ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦ hf j (mem_toFinset.mp hj)
  rw [Finset.sum_sub_distrib, bit_sum, lt_abs]
  right
  change _ < -(_ - ∑ j ∈ S.toFinset, (μ j).prob (f j))
  have he : (S.ncard:ℝ)*(1/(2*(k:ℝ))) = 2 * ((S.ncard:ℝ)/(4*k)) := by ring
  linarith only [hh,hm,he]

lemma cut_width (P : Params n d L h k m) :
    0 < n/k^8 ∧ n/k^8 ≤ n ∧ n ≤ 2*k^8*(n/k^8) := by
  have hk := P.kpos
  have hm := Nat.mod_add_div n (k^8)
  have ht := Nat.mod_lt n (show 0 < k^8 by positivity)
  have hl := P.cko (q:=8) (by decide)
  refine ⟨Nat.one_le_div_iff (by positivity) |>.mpr (P.kp (by decide)), Nat.div_le_self _ _, ?_⟩
  rw [mul_assoc]
  omega

lemma exp_step (P : Params n d L h k m) :
    (n:ℝ) ≤ (Real.exp ((n:ℝ)/(32768*k^10)))^2 := by
  have hk := P.rkp
  have hn := P.rnp
  have hu : 32768^2*(k:ℝ)^20 ≤ n := by
    calc
      _ ≤ (k:ℝ)^4*k^20 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (by norm_num : (32768:ℝ)^2 ≤ 1000^4)
          (pow_le_pow_left₀ (by norm_num) P.rk 4)
      _ = (k:ℝ)^24 := by ring
      _ ≤ _ := P.rkp' (by decide)
  calc
    _ ≤ ((n:ℝ)/(32768*k^10))^2 := by
      field_simp
      linarith only [hu]
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)) _

lemma exponent_lower (P : Params n d L h k m) (hw : 0 < w) (hz : w ≤ z)
    (hnw : n ≤ 2*k^8*w) :
    ((z/w:ℕ):ℝ) * (64 * ((n:ℝ)/(32768*k^10))) ≤
      ((z:ℝ)/(4*k))^2 / (8*(z+1)) := by
  have hk := P.rkp
  have hz1 : 1 ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
  have hz0 : 0 < (z:ℝ) := by linarith
  have h₁ : (n:ℝ) ≤ 2*(k:ℝ)^8*w := by exact_mod_cast hnw
  have h₂ : ((z/w:ℕ):ℝ)*w ≤ z := by exact_mod_cast Nat.div_mul_le_self z w
  calc
    _ ≤ ((z/w:ℕ):ℝ) * ((w:ℝ)/(256*k^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      linarith only [h₁]
    _ ≤ (z:ℝ)/(256*k^2) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h₂ (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [hz1]

lemma cut_union_error (P : Params n d L h k m) (hw : 0 < w) (hz : w ≤ z)
    (hnw : n ≤ 2*k^8*w) :
    (n:ℝ)^(20*(z/w)) * cutError k z ≤ 1/(n:ℝ)^11 := by
  let b := (n:ℝ)/(32768*k^10)
  let q := z/w
  let a := ((z:ℝ)/(4*k))^2 / (8*(z+1))
  have hn := P.rnp
  have hq : 1 ≤ q := (Nat.one_le_div_iff hw).mpr hz
  have h₁ : (n:ℝ)^(20*q)*2*n^11 ≤ Real.exp a := by
    calc
      _ ≤ (n:ℝ)^(20*q)*n*n^11 := by
        gcongr
        linarith only [P.rn]
      _ = (n:ℝ)^(20*q+1+11) := by rw [pow_add, pow_add, pow_one]
      _ ≤ (n:ℝ)^(32*q) := pow_le_pow_right₀ P.rn1 (by omega)
      _ ≤ ((Real.exp b)^2)^(32*q) := pow_le_pow_left₀ hn.le (exp_step P) _
      _ = Real.exp ((q:ℝ)*(64*b)) := by
        rw [← pow_mul, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (exponent_lower P hw hz hnw)
  unfold cutError
  rw [neg_div, Real.exp_neg, ← mul_assoc, mul_inv_le_iff₀ (Real.exp_pos a),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  exact h₁

lemma union_cuts {E : Type*} [Fintype E] (P : Params n d L h k m)
    (μ : Law Ω) (Q : E → Ω → Prop) (hw : 0 < w) (hz : w ≤ z)
    (hnw : n ≤ 2*k^8*w) (hc : Fintype.card E ≤ n^(20*(z/w)))
    (hp : ∀ e, μ.prob (fun g ↦ ¬ Q e g) ≤ cutError k z) :
    μ.prob (fun g ↦ ¬ ∀ e, Q e g) ≤ 1/(n:ℝ)^11 := by
  simp only [not_forall]
  refine le_trans (μ.prob_exists_le_mul (fun e g ↦ ¬ Q e g) hp) ?_
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    (show 0 ≤ cutError k z by unfold cutError; positivity)) (cut_union_error P hw hz hnw)

end Rota.Full.Pick
