import Arithmetic.Rank.Decidability.RankStrictKronecker

/-!
An attainment calculus. At a product optimum the two factors are
optimal at the same block size, and also at each other's minimum ranks.
The converse uses a product of block sizes. Disjoint union intersects
the sets of optimum sizes exactly.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 RankGap.Profiles
noncomputable section

variable (K : Type*) [Field K] (s t : GraphInput) (n : ℕ)

def Tight := val K s*n = cost K s n
def Attained := val K s ∈ ratios K (graph s)

theorem support : val K s*n ≤ cost K s n := by
  rcases Nat.eq_zero_or_pos n with h|h
  · rw [h,Nat.cast_zero,mul_zero]
    exact Nat.cast_nonneg _
  exact (le_div_iff₀ (Nat.cast_pos.mpr h)).mp (value_le h (minimum K _ _).1)

theorem tight_iff : Tight K s n ↔ (cost K s n:ℝ) ≤ val K s*n :=
  ⟨Eq.ge,fun h => le_antisymm (support K s n) h⟩

theorem attained_iff : Attained K s ↔ ∃ n, 0 < n ∧ Tight K s n := by
  constructor
  · rintro ⟨n,hn,r,hr,h⟩
    refine ⟨n,hn,(tight_iff _ _ _).mpr ?_⟩
    rw [h,div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
    exact Nat.cast_le.mpr ((minimum K _ _).2 hr)
  · rintro ⟨n,hn,h⟩
    exact ⟨n,hn,_,(minimum K _ n).1,(eq_div_iff (Nat.cast_pos.mpr hn).ne').mpr h⟩

theorem tight_multiple (h : Tight K s n) (m : ℕ) : Tight K s (n*m) := by
  apply (tight_iff _ _ _).mpr
  have hr := Nat.cast_le (α := ℝ) |>.mpr ((subadd K (graph s)).multiple n m)
  rw [Nat.cast_mul,←mul_assoc,h]
  simpa only [Nat.cast_mul] using hr

theorem positive_value_of_vertex (hs : 0 < s.1) : 1 ≤ val K s := by
  apply (glb K _).2
  rintro _ ⟨n,hn,r,⟨M,hM,rfl⟩,rfl⟩
  let f (u : Fin n) : Fin s.1 × Fin n := (⟨0,hs⟩,u)
  have he : M.submatrix f f = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hM.1 ⟨0,hs⟩ i j
  have h := Postfix.sampled_le M f f
  rw [he,Matrix.rank_one,Fintype.card_fin] at h
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),one_mul]
  exact Nat.cast_le.mpr h

theorem product_comm : cost K (product s t) n = cost K (product t s) n := by
  unfold cost least
  rw [product_profile,product_profile]
  congr 1
  let e := Equiv.prodComm (Fin s.1) (Fin t.1)
  apply RankGap.Ternary.Export.congr_rank K e
  intro i j
  simp only [strong,ne_eq,e.injective.eq_iff]
  exact and_congr_right (fun _ => and_comm)

theorem tight_product (m : ℕ) (hs : Tight K s n) (ht : Tight K t m) :
    Tight K (product s t) (n*m) := by
  apply (tight_iff _ _ _).mpr
  rw [product_value,Nat.cast_mul,mul_mul_mul_comm,hs,ht]
  exact_mod_cast product_upper K s t n m

theorem tight_project (hs : 0 < val K s) (h : Tight K (product s t) n) :
    Tight K t n ∧ Tight K s (cost K t n) := by
  have hw := Nat.cast_le (α := ℝ) |>.mpr (product_lower K s t n)
  have he := support K s (cost K t n)
  change val K (product s t)*n = _ at h
  rw [←h,product_value,mul_assoc] at hw
  have ht : Tight K t n := (tight_iff _ _ _).mpr
    (le_of_mul_le_mul_left (he.trans hw) hs)
  exact ⟨ht,(tight_iff _ _ _).mpr (by rw [ht] at hw; exact hw)⟩

theorem tight_both (hs : 0 < s.1) (ht : 0 < t.1) (h : Tight K (product s t) n) :
    Tight K s n ∧ Tight K t n ∧ Tight K s (cost K t n) ∧ Tight K t (cost K s n) := by
  have h' : Tight K (product t s) n := by
    unfold Tight at h ⊢
    rw [product_value,product_comm,mul_comm (val K t),←product_value]
    exact h
  have h₁ := tight_project K s t n (zero_lt_one.trans_le (positive_value_of_vertex K s hs)) h
  have h₂ := tight_project K t s n (zero_lt_one.trans_le (positive_value_of_vertex K t ht)) h'
  exact ⟨h₂.1,h₁.1,h₁.2,h₂.2⟩

theorem product_attained (hs : 0 < s.1) (ht : 0 < t.1) :
    Attained K (product s t) ↔ Attained K s ∧ Attained K t := by
  rw [attained_iff,attained_iff,attained_iff]
  constructor
  · rintro ⟨n,hn,h⟩
    obtain ⟨h₁,h₂,_⟩ := tight_both K s t n hs ht h
    exact ⟨⟨n,hn,h₁⟩,⟨n,hn,h₂⟩⟩
  · rintro ⟨⟨n,hn,h₁⟩,⟨m,hm,h₂⟩⟩
    exact ⟨n*m,Nat.mul_pos hn hm,tight_product K s t n m h₁ h₂⟩

theorem sum_cost : cost K (join s t) n = cost K s n + cost K t n :=
  (minimum K _ n).unique (join_profile (minimum K _ n) (minimum K _ n))

theorem tight_sum : Tight K (join s t) n ↔ Tight K s n ∧ Tight K t n := by
  unfold Tight
  rw [sum_value,sum_cost,Nat.cast_add,add_mul]
  constructor
  · intro h
    constructor <;> linarith only [h,support K s n,support K t n]
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]

theorem sum_attained : Attained K (join s t) ↔ Attained K s ∧ Attained K t := by
  rw [attained_iff,attained_iff,attained_iff]
  constructor
  · rintro ⟨n,hn,h⟩
    obtain ⟨h₁,h₂⟩ := (tight_sum K s t n).mp h
    exact ⟨⟨n,hn,h₁⟩,⟨n,hn,h₂⟩⟩
  · rintro ⟨⟨n,hn,h₁⟩,⟨m,hm,h₂⟩⟩
    refine ⟨n*m,Nat.mul_pos hn hm,(tight_sum _ _ _ _).mpr
      ⟨tight_multiple K s n h₁ m,?_⟩⟩
    rw [mul_comm]
    exact tight_multiple K t m h₂ n

end
end RankUniversal.Graphs.Strict
