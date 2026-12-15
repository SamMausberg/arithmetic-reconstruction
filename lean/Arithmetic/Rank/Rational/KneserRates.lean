import Arithmetic.Rank.Rational.KneserStability

/-! Two-sided comparison of limiting excess. -/
namespace RankGap.Profiles
open Graph922
variable {K α : Type*} [Field K] [Fintype α] {G : SimpleGraph α}

theorem affine_bound {a b c : ℝ} (hc : 0 < c)
    (h : ∀ n, 0 < n → ∀ r ∈ rankSet K G n, a*n ≤ b*n + c*r) :
    a ≤ b + c*fractionalHaemers K G := by
  rw [add_comm b,← sub_le_iff_le_add,mul_comm c,←div_le_iff₀ hc]
  apply le_csInf (ratios_nonempty K G)
  rintro _ ⟨n,hn,r,hr,rfl⟩
  rw [div_le_div_iff₀ hc (Nat.cast_pos.mpr hn),sub_mul,mul_comm (r:ℝ),sub_le_iff_le_add,add_comm]
  exact h n hn r hr

end RankGap.Profiles

namespace RankGap.Kneser.Lift
open Module Transfer Graph922 Profiles
noncomputable section
variable {K α : Type*} [Field K] [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {m f t : ℕ}

theorem rate_lower (hm : 0 < m) (ht : 2*m < f+3) (G : SimpleGraph α) (K : Type*) [Field K] :
    (f:ℝ)+3 ≤ m*fractionalHaemers K (graph G f m) := by
  have hc : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [mul_comm,← div_le_iff₀ hc]
  apply le_csInf (ratios_nonempty K _)
  rintro _ ⟨n,hn,r,hr,rfl⟩
  rw [div_le_div_iff₀ hc (Nat.cast_pos.mpr hn),mul_comm (r:ℝ)]
  exact_mod_cast lower hm ht hr

theorem rate_bounds (hm : 0 < m) (ht : 2*m < f+3)
    (h : ∀ n, 0 < n → ∀ r ∈ rankSet K G n, 3*n ≤ r) :
    let x := fractionalHaemers K G - 3
    let y := m*fractionalHaemers K (graph G f m) - ((f:ℝ)+3)
    y ≤ x ∧ x ≤ (loss α f m:ℝ) * y := by
  let B := fractionalHaemers K (graph G f m)
  let A := fractionalHaemers K G
  let C := (loss α f m:ℝ)
  have h₁ : m*B ≤ (f:ℝ) + A := by
    have p : m*B ≤ (f:ℝ) + 1*fractionalHaemers K G := by
      apply affine_bound (by norm_num)
      intro n hn r hr
      obtain ⟨a,ha,hu⟩ := upper m f hr (h n hn r hr)
      have hh := at_least ha
      have hl : (a:ℝ) ≤ (f:ℝ)*n + r := by exact_mod_cast hu
      rw [Nat.cast_mul] at hh
      unfold B
      nlinarith only [hh,hl]
    simpa only [one_mul] using p
  have hc : 0 < C := by
    unfold C
    exact Nat.cast_pos.mpr (by unfold loss;omega)
  have h₂ : A ≤ 3-C*((f:ℝ)+3) + C*m*B := by
    apply affine_bound (mul_pos hc (Nat.cast_pos.mpr hm))
    intro n _ r hr
    obtain ⟨s,hs,hs'⟩ := replicate m hr
    obtain ⟨a,ha,ha'⟩ := stability hm ht hs
    have hs₀ := base hm ht hs
    have ht' : (a:ℝ) ≤ 3*n + C*((s-(f+3)*n:ℕ):ℝ) := by
      unfold C
      exact_mod_cast ha'
    rw [Nat.cast_sub hs₀,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at ht'
    have hsr : (s:ℝ) ≤ (m:ℝ)*r := by exact_mod_cast hs'
    have h' : A*n ≤ (a:ℝ) := at_least ha
    nlinarith only [h',ht',mul_le_mul_of_nonneg_left hsr hc.le]
  change m*B-((f:ℝ)+3) ≤ A-3 ∧ A-3 ≤ C*(m*B-((f:ℝ)+3))
  constructor
  · linarith only [h₁]
  nlinarith only [h₂]

theorem threshold (hm : 0 < m) (ht : 2*m < t)
    (h : ∀ n, 0 < n → ∀ r ∈ rankSet K G n, 3*n ≤ r) :
    fractionalHaemers K (change G t m) = (t:ℝ)/m ↔ fractionalHaemers K G = 3 := by
  have he : 2*m < t-3+3 := by omega
  have ha := rate_lower hm he G K
  have hb := rate_bounds hm he h
  have hc : ((t-3:ℕ):ℝ)+3 = (t:ℝ) := by exact_mod_cast (show t-3+3=t by omega)
  dsimp only at hb
  rw [hc] at ha hb
  rw [change,eq_div_iff (Nat.cast_pos.mpr hm).ne',mul_comm]
  constructor
  · intro hv
    rw [hv,sub_self,mul_zero] at hb
    linarith only [hb.1,hb.2]
  intro hv
  rw [hv] at hb
  linarith only [ha,hb.1]

end
end RankGap.Kneser.Lift
