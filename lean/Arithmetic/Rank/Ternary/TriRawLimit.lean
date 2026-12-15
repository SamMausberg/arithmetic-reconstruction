import Arithmetic.Rank.Ternary.TriRawRank

/-!
# Numerical consequences of the stable comparison

The rate of the raw circuit graph is three precisely when the
noncommutative equations have arbitrarily accurate normalized-rank
solutions. The estimates hold for every characteristic.
-/

namespace RankGap.Ternary.Raw

open NCPoly Graph922

variable {Γ σ τ : Type*} [Fintype σ] [Fintype τ] (F : Matrix σ τ (Expr Γ))
    (K : Type*) [Field K]

theorem ratios_ne : (ratios K (G F)).Nonempty := by
  obtain ⟨_,_,_,hr,_⟩ := comparison F K 1
  exact ⟨_,1,Nat.one_pos,_,hr.1,rfl⟩

omit [Fintype σ] in
theorem costs_ne : (costs K F).Nonempty :=
  ⟨_,1,Nat.one_pos,0,rfl⟩

omit [Fintype σ] in
theorem costs_nonneg {x : ℝ} (hx : x ∈ costs K F) : 0 ≤ x := by
  obtain ⟨_,_,_,rfl⟩ := hx
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem ratios_lower {x : ℝ} (hx : x ∈ ratios K (G F)) :
    3 + sInf (costs K F)/(factor F : ℝ) ≤ x := by
  obtain ⟨n,hn,r,hr,rfl⟩ := hx
  obtain ⟨X,hX⟩ := from_rank F K hr
  have c : sInf (costs K F) ≤ (NCPoly.rank F X : ℝ)/n :=
    csInf_le ⟨0,fun _ h => costs_nonneg F K h⟩ ⟨n,hn,X,rfl⟩
  have le : (NCPoly.rank F X : ℝ) / factor F ≤ ((r-3*n : ℕ) : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (factor_pos F))).mpr (by rw [mul_comm]; exact_mod_cast hX)
  apply (add_le_add_left (div_le_div_of_nonneg_right c (Nat.cast_nonneg _)) (3:ℝ)).trans
  rw [div_right_comm]
  apply (add_le_add_left (div_le_div_of_nonneg_right le (Nat.cast_nonneg n)) _).trans
  rw [Nat.cast_sub (bounded F K hr),Nat.cast_mul,Nat.cast_ofNat,sub_div,
    mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne',add_sub_cancel]

theorem numerical : 3 + sInf (costs K F)/(factor F : ℝ) ≤ fractionalHaemers K (G F) ∧
    fractionalHaemers K (G F) ≤ 3 + sInf (costs K F) := by
  have low := @ratios_lower _ _ _ _ _ F K _
  refine ⟨le_csInf (ratios_ne F K) (fun _ h => low h),?_⟩
  rw [add_comm,←sub_le_iff_le_add]
  apply le_csInf (costs_ne F K)
  rintro _ ⟨n,hn,X,rfl⟩
  obtain ⟨r,hr,b⟩ := top F X
  have e : fractionalHaemers K (G F) ≤ (r:ℝ)/n :=
    csInf_le ⟨_,fun _ h => low h⟩ ⟨n,hn,r,hr,rfl⟩
  rw [sub_le_iff_le_add,add_comm]
  apply e.trans
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))).mpr
  rw [add_mul,div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  exact_mod_cast b

theorem value_iff : fractionalHaemers K (G F) = 3 ↔ sInf (costs K F) = 0 := by
  obtain ⟨lo,hi⟩ := numerical F K
  constructor
  · intro h
    rw [h] at lo
    have z : sInf (costs K F)/(factor F : ℝ) ≤ 0 := le_of_add_le_add_left
      (show 3 + sInf (costs K F)/(factor F : ℝ) ≤ 3 + 0 by rwa [add_zero])
    rw [div_le_iff₀ (Nat.cast_pos.mpr (factor_pos F)),zero_mul] at z
    exact le_antisymm z (le_csInf (costs_ne F K) (fun _ h => costs_nonneg F K h))
  · intro h
    rw [h,zero_div,add_zero] at lo
    rw [h,add_zero] at hi
    exact le_antisymm hi lo

/-- Approximation is measured by the rank of the full block matrix.
No exact finite solution is required. -/
def Approximable : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
    ∃ X : Γ → Matrix (Fin N) (Fin N) K, (NCPoly.rank F X : ℝ) / N < ε

omit [Fintype σ] in
theorem approximable_iff : Approximable F K ↔ sInf (costs K F) = 0 := by
  have bd : BddBelow (costs K F) := ⟨0,fun _ h => costs_nonneg F K h⟩
  constructor
  · intro h
    refine le_antisymm ?_ (le_csInf (costs_ne F K) (fun _ h => costs_nonneg F K h))
    by_contra bad
    obtain ⟨n,hn,X,e⟩ := h _ (lt_of_not_ge bad)
    exact (not_lt_of_ge (csInf_le bd ⟨n,hn,X,rfl⟩)) e
  · intro h ε pos
    obtain ⟨x,⟨n,hn,X,rfl⟩,e⟩ :=
      exists_lt_of_csInf_lt (costs_ne F K) (h.trans_lt pos)
    exact ⟨n,hn,X,e⟩

theorem rate_three : fractionalHaemers K (G F) = 3 ↔ Approximable F K :=
  (value_iff F K).trans (approximable_iff F K).symm

end RankGap.Ternary.Raw
