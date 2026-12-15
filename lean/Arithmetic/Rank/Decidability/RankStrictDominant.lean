import Arithmetic.Rank.Decidability.RankStrictTight

/-!
At a graph join only the factors of largest fractional Haemers
value need to attain. Flexible block sizes synchronize an exact
witness in a dominant factor with a strict approximation elsewhere.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 RankGap.Profiles
noncomputable section

variable (K : Type*) [Field K] (s t : GraphInput)

theorem max_cost (n : ℕ) : cost K (link s t) n = max (cost K s n) (cost K t n) :=
  (minimum K _ n).unique (link_profile (minimum K _ n) (minimum K _ n))

theorem tight_link (n : ℕ) :
    Tight K (link s t) n ↔
      (cost K s n:ℝ) ≤ val K (link s t)*n ∧ (cost K t n:ℝ) ≤ val K (link s t)*n := by
  rw [tight_iff,max_cost,Nat.cast_max,max_le_iff]

theorem reach (x : ℝ) (hs : val K s ≤ x) (h : val K s = x → Attained K s) :
    ∃ n, 0 < n ∧ ∀ m : ℕ, (cost K s (n*m):ℝ) ≤ x*(n*m:ℕ) := by
  have hw : ∃ n, 0 < n ∧ (cost K s n:ℝ) ≤ x*n := by
    rcases hs.eq_or_lt with he|hl
    · obtain ⟨n,hn,ht⟩ := (attained_iff _ _).mp (h he)
      rw [←he]
      exact ⟨n,hn,(tight_iff _ _ _).mp ht⟩
    · obtain ⟨n,hn,ht⟩ := near_ratio K s 1 (by simpa using hl)
      exact ⟨n,hn,by simpa using ht.le⟩
  obtain ⟨n,hn,ht⟩ := hw
  refine ⟨n,hn,fun m => ?_⟩
  have hr := Nat.cast_le (α := ℝ) |>.mpr ((subadd K (graph s)).multiple n m)
  rw [Nat.cast_mul] at hr
  rw [Nat.cast_mul,←mul_assoc]
  exact hr.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m))

theorem max_attained :
    Attained K (link s t) ↔
      (val K t ≤ val K s → Attained K s) ∧
      (val K s ≤ val K t → Attained K t) := by
  rw [attained_iff]
  constructor
  · rintro ⟨n,hn,h⟩
    obtain ⟨h₁,h₂⟩ := (tight_link K s t n).mp h
    rw [max_value] at h₁ h₂
    constructor
    · intro ht
      rw [max_eq_left ht] at h₁
      exact (attained_iff _ _).mpr ⟨n,hn,(tight_iff _ _ _).mpr h₁⟩
    · intro hs
      rw [max_eq_right hs] at h₂
      exact (attained_iff _ _).mpr ⟨n,hn,(tight_iff _ _ _).mpr h₂⟩
  · rintro ⟨hs,ht⟩
    obtain ⟨n,hn,h₁⟩ := reach K s _ (le_max_left _ (val K t))
      (fun he => hs ((le_max_right _ _).trans he.ge))
    obtain ⟨m,hm,h₂⟩ := reach K t _ (le_max_right (val K s) _)
      (fun he => ht ((le_max_left _ _).trans he.ge))
    refine ⟨n*m,Nat.mul_pos hn hm,(tight_link _ _ _ _).mpr ?_⟩
    rw [max_value]
    exact ⟨h₁ m,by rw [mul_comm n m]; exact h₂ n⟩

end
end RankUniversal.Graphs.Strict
