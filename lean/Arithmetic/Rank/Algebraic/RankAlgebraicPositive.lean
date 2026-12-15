import Arithmetic.Rank.Algebraic.RankAlgebraicSpread

/-!
All inequalities use just one specified real embedding. The rational
choices are a small common scale and one approximation per basis element.
-/
namespace RankAlgebraic
noncomputable section
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem small_scale (x : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, 0 < (q:ℝ) ∧ ∀ i, |(q:ℝ)*x i| < ε := by
  let C := ∑ i, |x i|
  have hc : 0 ≤ C := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (div_pos hε (by linarith : 0 < C+1))
  have h := (lt_div_iff₀ (by linarith : 0 < C+1)).mp hq'
  refine ⟨q,hq,fun i => ?_⟩
  rw [abs_mul,abs_of_pos hq]
  have hx : |x i| ≤ C := Finset.single_le_sum (f := fun i => |x i|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hx.trans (by linarith)) hq.le) h

namespace Dual
variable (s : Dual K ι) (σ : K →ₐ[ℚ] ℝ)
local notation "d" => (Fintype.card ι:ℝ)

omit [Nonempty ι] in
theorem centre_eq (t : ι → ℚ) (q : ℚ) (hq : q ≠ 0) :
    s.centre t + ∑ i, s.bump t q i * ((q:K)*s.d i) = 1 := by
  rw [centre,← Finset.sum_add_distrib,←s.unit]
  have : (q:K) ≠ 0 := by exact_mod_cast hq
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold bump
  field_simp
  ring

theorem centre_lower {t : ι → ℚ} {q : ℚ} (hq : q ≠ 0)
    (hd : ∀ i, |(q:ℝ)*σ (s.d i)| < 1/2)
    (hb : ∀ i, 0 < σ (s.bump t q i) ∧ σ (s.bump t q i) < 1/d) :
    1/2 ≤ σ (s.centre t) := by
  have h := congrArg σ (s.centre_eq t q hq)
  simp only [map_add,map_sum,map_mul,map_ratCast,map_one] at h
  have h₁ : ∑ i, σ (s.bump t q i) * ((q:ℝ)*σ (s.d i)) ≤ 1/2 := by
    rw [←sum_uniform (ι := ι) (1/2:ℝ)]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [mul_comm]
    exact mul_le_mul (le_trans (le_abs_self _) (hd i).le) (hb i).2.le
      (hb i).1.le (by norm_num)
  linarith

include s in
theorem positive : ∃ s' : Dual K (ι × Bool), s'.Positive σ := by
  have hc : 0 < d := by exact_mod_cast (Fintype.card_pos (α := ι))
  obtain ⟨q,hq,hd⟩ := small_scale (fun i => σ (s.d i)) (by norm_num : (0:ℝ)<1/2)
  have hq' : q ≠ 0 := by exact_mod_cast hq.ne'
  have ht (i : ι) : ∃ r : ℚ, σ (s.b i) - (1/d)*(q:ℝ) < r ∧ (r:ℝ) < σ (s.b i) :=
    exists_rat_btwn (sub_lt_self _ (by positivity))
  choose t ht using ht
  have hb (i : ι) : 0 < σ (s.bump t q i) ∧ σ (s.bump t q i) < 1/d := by
    rw [bump,map_div₀,map_sub,map_ratCast,map_ratCast]
    refine ⟨div_pos (sub_pos.mpr (ht i).2) hq,(div_lt_iff₀ hq).mpr ?_⟩
    linarith only [(ht i).1]
  have hL := s.centre_lower σ hq' hd hb
  refine ⟨s.spread t q hq',s.spread_sum _ _ _,?_,?_⟩
  · rintro ⟨i,(_|_)⟩ <;> simp [spread,pair,map_ofNat,-one_div] <;> linarith only [(hb i).1,(hb i).2]
  · rintro ⟨i,(_|_)⟩ <;> simp [spread,pair] <;> linarith only [hL,abs_lt.mp (hd i)]

end Dual
end
end RankAlgebraic
