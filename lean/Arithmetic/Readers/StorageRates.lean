import Arithmetic.Readers.StorageSizes
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Asymptotic rates and their identification with the original LP.
The exact finite bounds are in StorageSizes.
-/
noncomputable section
open Filter Topology
open scoped Classical
namespace ExactStorage

lemma normalized_limit {f g : ℕ → ℕ} {r c : ℝ}
    (h : ∀ n : ℕ, (n:ℝ)*r ≤ f n ∧ f n ≤ g n ∧ (g n:ℝ) ≤ n*r + c) :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 r) ∧
      Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (𝓝 r) := by
  have step (u : ℕ → ℕ)
      (p : ∀ n : ℕ, (n:ℝ)*r ≤ u n) (q : ∀ n : ℕ, (u n:ℝ) ≤ n*r + c) :
      Tendsto (fun n : ℕ => (u n:ℝ)/n) atTop (𝓝 r) := by
    have top : Tendsto (fun n : ℕ => r + c/n) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x:=r)).add (tendsto_const_div_atTop_nhds_zero_nat c)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have b : (0:ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ b,mul_comm]
      exact p n
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have b : (0:ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ b,add_mul,div_mul_cancel₀ _ b.ne',mul_comm]
      exact q n
  exact ⟨step f (fun n => (h n).1) (fun n =>
      (Nat.cast_le.mpr (h n).2.1).trans (h n).2.2),
    step g (fun n => (h n).1.trans (Nat.cast_le.mpr (h n).2.1)) (fun n => (h n).2.2)⟩

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype V] [Fintype K]

theorem four_rates (A : Fin 4 → Submodule K V) :
    ∃ r : ℝ, IsLeast {b : ℝ | ∃ z : Finset (Fin 4) → ℝ, TypeLP A z ∧ b = ∑ t, z t} r ∧
      (∀ N : ℕ, adaptiveOpt A N = ⌈(N:ℝ)*r⌉₊ ∧ linearOpt A N = adaptiveOpt A N) ∧
      Tendsto (fun N : ℕ => (adaptiveOpt A N:ℝ)/N) atTop (𝓝 r) ∧
      Tendsto (fun N : ℕ => (linearOpt A N:ℝ)/N) atTop (𝓝 r) := by
  refine ⟨_,four_lp A,four_minima A,normalized_limit (c:=1) ?_⟩
  intro n
  obtain ⟨h,k⟩ := four_minima A n
  rw [k,h]
  exact ⟨Nat.le_ceil _,le_rfl,(Nat.ceil_lt_add_one
    (mul_nonneg (Nat.cast_nonneg _) (fourRate_nonneg _ _ _ _))).le⟩

variable [Fintype I] [DecidableEq I] {A : I → Submodule K V}

theorem NoTriple.rates (nt : NoTriple A) :
    ∃ r : ℝ, IsLeast {b : ℝ | ∃ z : Finset I → ℝ, TypeLP A z ∧ b = ∑ t, z t} r ∧
      (∀ N : ℕ, (N:ℝ)*r ≤ adaptiveOpt A N ∧ adaptiveOpt A N ≤ linearOpt A N ∧
        (linearOpt A N:ℝ) ≤ N*r + (doubledSaving A : ℝ)/2) ∧
      (∀ n : ℕ, (adaptiveOpt A (2*n):ℝ) = 2*n*r ∧ linearOpt A (2*n) = adaptiveOpt A (2*n)) ∧
      Tendsto (fun N : ℕ => (adaptiveOpt A N:ℝ)/N) atTop (𝓝 r) ∧
      Tendsto (fun N : ℕ => (linearOpt A N:ℝ)/N) atTop (𝓝 r) := by
  have b (N : ℕ) : (N:ℝ)*pairRate A ≤ adaptiveOpt A N ∧
      adaptiveOpt A N ≤ linearOpt A N ∧
      (linearOpt A N:ℝ) ≤ N*pairRate A + (doubledSaving A : ℝ)/2 := by
    obtain ⟨lo,mid,_⟩ := nt.minima N
    obtain ⟨S,_,h,c⟩ := pair_block_gap nt N
    exact ⟨lo,mid,(Nat.cast_le.mpr (linearOpt_le
      (show linearSize A N S.card from ⟨S,rfl,c⟩))).trans h⟩
  exact ⟨_,nt.lp,b,nt.even_minima,normalized_limit b⟩

end ExactStorage
end
