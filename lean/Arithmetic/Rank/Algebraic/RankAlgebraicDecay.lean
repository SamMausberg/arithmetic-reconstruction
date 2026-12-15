import Arithmetic.Rank.Algebraic.RankAlgebraicMatrix

/-!
Left multiplication contracts rows perpendicular to the prescribed
positive eigenvector. The contraction constant 1/4 absorbs the linear
growth of the rank errors incurred by commuting powers.
-/
namespace RankAlgebraic.Recurrence
noncomputable section
variable {ι : Type*} [Fintype ι] (S : Recurrence ι)

def step (x : ι → ℝ) (i : ι) := ∑ j, (S.M i j:ℝ)*x j
def advance (u : ι → ℝ) (j : ι) := ∑ i, u i * (S.M i j:ℝ)
def mass (u : ι → ℝ) := ∑ i, |u i|

theorem mass_nonneg (u : ι → ℝ) : 0 ≤ mass u := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem dual (u x : ι → ℝ) :
    ∑ j, S.advance u j * x j = ∑ i, u i * S.step x i := by
  simp only [advance,step,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem perpendicular {u : ι → ℝ} (hu : ∑ i, u i * S.v i = 0) :
    ∑ i, S.advance u i * S.v i = 0 := by
  rw [S.dual]
  simp only [step,S.eigen,mul_left_comm (u _) S.beta,←Finset.mul_sum,hu,mul_zero]

theorem contracts [Nonempty ι] {u : ι → ℝ} (hu : ∑ i, u i * S.v i = 0) :
    mass (S.advance u) ≤ mass u / 4 := by
  let r := (Fintype.card ι:ℝ)
  have hr : 0 < r := by unfold r; exact_mod_cast (Fintype.card_pos (α := ι))
  have hm (j : ι) : |S.advance u j| ≤ mass u * (1/(4*r)) := by
    have he : S.advance u j = ∑ i, u i * ((S.M i j:ℝ) - S.v i*S.w j) := by
      simp only [advance,mul_sub,Finset.sum_sub_distrib,←mul_assoc,←Finset.sum_mul,hu,
        zero_mul,sub_zero]
    rw [he,mass,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (S.near i j) (abs_nonneg _)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hm j)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change r * (mass u * (1/(4*r))) ≤ _
  exact le_of_eq (by field_simp)

theorem weighted_bound {x u : ι → ℝ} {A : ℝ} (hx : ∀ i, |x i| ≤ A) :
    |∑ i, u i * x i| ≤ mass u * A := by
  rw [mass,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

structure Bounded (x : ℕ → ι → ℝ) (N D : ℝ) : Prop where
  nonneg : 0 ≤ N
  error_nonneg : 0 ≤ D
  bound : ∀ l i, |x l i| ≤ N
  recurrence : ∀ l i, |x l i - S.step (x (l+1)) i| ≤ (l+1:ℝ)*D

namespace Bounded
variable {S} {x : ℕ → ι → ℝ} {N D : ℝ} (h : S.Bounded x N D)
include h

theorem single (l : ℕ) (u : ι → ℝ) :
    |∑ i, u i * x l i| ≤ mass u * ((l+1:ℝ)*D) +
      |∑ i, S.advance u i * x (l+1) i| := by
  have he := weighted_bound (u := u) (x := fun i => x l i - S.step (x (l+1)) i)
    (h.recurrence l)
  simp only [mul_sub,Finset.sum_sub_distrib,←S.dual] at he
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he)

theorem iterate [Nonempty ι] (q l : ℕ) {u : ι → ℝ} (hu : ∑ i, u i*S.v i = 0) :
    |∑ i, u i * x l i| ≤ mass u * (2*((l:ℝ)+1)*D+N/2^q) := by
  have hn := h.nonneg
  have hd := h.error_nonneg
  have hm := mass_nonneg u
  induction q generalizing l u with
  | zero =>
    refine (weighted_bound (u := u) (h.bound l)).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [pow_zero,div_one]
    exact le_add_of_nonneg_left (by positivity)
  | succ q ih =>
    apply (h.single l u).trans
    have ht := ih (l+1) (S.perpendicular hu) (mass_nonneg _)
    push_cast at ht
    have ht' := ht.trans (mul_le_mul_of_nonneg_right (S.contracts hu) (by positivity))
    apply (add_le_add le_rfl ht').trans
    rw [pow_succ]
    rw [← div_div]
    apply sub_nonneg.mp
    convert (show 0 ≤ mass u * l * D / 2 + mass u * (N/2^q) / 4 by positivity)
      using 1
    all_goals ring

theorem estimate [Nonempty ι] {u : ι → ℝ} (hu : ∑ i, u i*S.v i = 0) :
    |∑ i, u i * x 0 i| ≤ mass u * (2*D) := by
  by_contra! hlt
  let a := |∑ i, u i*x 0 i| - mass u*(2*D)
  have ha : 0 < a := sub_pos.mpr hlt
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (mass u*N/a) (by norm_num : (1:ℝ)<2)
  have he := (div_lt_iff₀ ha).mp hk
  have hk' : mass u * (N/2^k) < a := by
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity),mul_comm a]
    exact he
  have hi := h.iterate k 0 hu
  simp only [Nat.cast_zero,zero_add,mul_one,mul_add] at hi
  unfold a at hk'
  linarith

end Bounded
end
end RankAlgebraic.Recurrence
