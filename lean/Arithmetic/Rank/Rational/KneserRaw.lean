import Arithmetic.Rank.Ternary.TriRawLimit
import Arithmetic.Rank.Rational.KneserRates

/-!
# A fixed rational target tests arbitrary noncommutative rank constraints

No switch is used in this section. Approximation in the rank metric
is detected by the value. Finite exact solutions are detected by equality
at the corresponding block size.
-/
namespace RankGap.Ternary.Raw
open Graph922 NCPoly Profiles Kneser.Lift
noncomputable section
open scoped Classical

variable {Γ σ τ : Type*} [Fintype σ] [Fintype τ] (F : Matrix σ τ (Expr Γ))
    (K : Type*) [Field K] {t m n : ℕ}

def lifted (F : Matrix σ τ (Expr Γ)) (t m : ℕ) := change (G F) t m
def scale (F : Matrix σ τ (Expr Γ)) (t m : ℕ) := factor F * loss (Label F) (t-3) m

theorem rate (hm : 0 < m) (ht : 2*m < t) :
    fractionalHaemers K (lifted F t m) = (t:ℝ)/m ↔ Approximable F K := by
  letI := nonempty F
  exact (threshold (G:=G F) (K:=K) hm ht (fun _ _ _ hr => bounded F K hr)).trans
    (rate_three F K)

theorem across (hm : 0 < m) (ht : 2*m < t) (n : ℕ) :
    ∃ c d, IsLeast {r | ∃ X : Γ → Matrix (Fin n) (Fin n) K, r = NCPoly.rank F X} c ∧
      IsLeast (rankSet K (lifted F t m) (m*n)) (t*n+d) ∧ d ≤ c ∧ c ≤ scale F t m * d := by
  letI := nonempty F
  have ht' : 2*m < t-3+3 := by omega
  have hx : t-3+3=t := by omega
  obtain ⟨c,a,hc,ha,h₁,h₂⟩ := comparison F K n
  have h₃ := (minimum K (G F) n).unique ha
  have h₄ := Kneser.Lift.bounds hm ht' (bounded F K (minimum K (G F) n).1)
  have hr := Kneser.Lift.base hm ht' (minimum K (Kneser.Lift.graph (G F) (t-3) m) (m*n)).1
  dsimp only at h₄
  rw [hx] at hr
  rw [h₃,Nat.add_sub_cancel_left,hx] at h₄
  refine ⟨c,_,hc,?_,h₄.1.trans h₁,?_⟩
  · rw [Nat.add_sub_of_le hr]
    exact minimum _ _ _
  exact h₂.trans ((Nat.mul_le_mul_left _ h₄.2).trans_eq (Nat.mul_assoc _ _ _).symm)

theorem exact_at (hm : 0 < m) (ht : 2*m < t) (n : ℕ) :
    t*n ∈ rankSet K (lifted F t m) (m*n) ↔ Compile.HasSolution F K n := by
  obtain ⟨c,d,hc,hd,h₁,h₂⟩ := across F K hm ht n
  constructor
  · intro h
    have hz : d=0 := by have := hd.2 h;omega
    rw [hz,mul_zero] at h₂
    obtain ⟨X,hX⟩ := hc.1
    exact ⟨X,(Compile.rank_zero_iff F X).mp (hX.symm.trans (Nat.eq_zero_of_le_zero h₂))⟩
  rintro ⟨X,hX⟩
  have h := h₁.trans (hc.2 ⟨X,((Compile.rank_zero_iff F X).mpr hX).symm⟩)
  exact (show t*n+d = t*n by omega) ▸ hd.1

theorem lifted_estimate (hm : 0 < m) (ht : 2*m < t) :
    let x := sInf (costs K F)
    let y := m*fractionalHaemers K (lifted F t m) - t
    y ≤ x ∧ x ≤ (scale F t m:ℝ) * y := by
  letI := nonempty F
  have h₀ := rate_bounds (G:=G F) (K:=K) (f:=t-3) hm (by omega) (fun _ _ _ h => bounded F K h)
  have he : ((t-3:ℕ):ℝ)+3=(t:ℝ) := by exact_mod_cast (show t-3+3=t by omega)
  dsimp only at h₀
  rw [he] at h₀
  obtain ⟨h₁,h₂⟩ := numerical F K
  rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ (Nat.cast_pos.mpr (factor_pos F)),mul_comm] at h₁
  refine ⟨h₀.1.trans (by linarith only [h₂]),?_⟩
  dsimp only [scale]
  rw [Nat.cast_mul,mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₀.2 (Nat.cast_nonneg _))

end
end RankGap.Ternary.Raw
