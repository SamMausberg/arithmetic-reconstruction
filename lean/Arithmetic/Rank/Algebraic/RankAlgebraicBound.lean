import Arithmetic.Rank.Algebraic.RankAlgebraicSystem

/-!
A single explicit error penalty works for every union of coordinate
types. We need only a rough polynomial in the number of types and
their widths.
-/
namespace RankAlgebraic.Recurrence
open RankGap.Transfer Module LinearMap
noncomputable section
open scoped Classical
variable {ι K W : Type*} [Fintype ι] [Field K] [AddCommGroup W] [Module K W]

def slope (r : ℕ) := 2*(r+1)*(r+1)
def loss (S : Recurrence ι) := ∑ i, slope (S.width i)
def penalty (S : Recurrence ι) :=
  let r := Fintype.card ι
  r*(r*(r+1)) + r*(2*S.loss) + (r*r+1)

theorem loss_ge (S : Recurrence ι) (i : ι) : slope (S.width i) ≤ S.loss :=
  Finset.single_le_sum (f := fun i => slope (S.width i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem slope_upper (l r d : ℕ) :
    r*((l+2)*d)+d ≤ (l+1)*slope r*d := by
  unfold slope
  ring_nf
  omega

theorem slope_lower (l r d : ℕ) :
    r*(r*((l+2)*d)) ≤ (l+1)*slope r*d := by
  unfold slope
  ring_nf
  omega

theorem step_slots (S : Recurrence ι) (x : ι → ℝ) (i : ι) :
    S.step x i = ∑ a : S.Slot i, x a.1 := by
  simp [Fintype.sum_sigma,step]

namespace System
variable {S : Recurrence ι} [FiniteDimensional K W] {s : S.System K W} {d : ℕ}

def x (s : S.System K W) (l : ℕ) (i : ι) := (s.size l i:ℝ)
def pick (s : S.System K W) (H : Finset ι) := ∑ i ∈ H, s.E i

namespace Good
variable (h : s.Good d)
include h

theorem discrepancy (l : ℕ) (i : ι) :
    |s.x l i - S.step (s.x (l+1)) i| ≤ (l+1:ℝ)*((S.loss*d:ℕ):ℝ) := by
  have hl : (l+1)*slope (S.width i)*d ≤ (l+1)*S.loss*d :=
    Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ (S.loss_ge i))
  have h₁ := (h.lower l i).trans
    (Nat.add_le_add_left ((slope_lower l _ d).trans hl) _)
  have h₂ := (h.upper l i).trans
    (Nat.add_le_add_left ((slope_upper l _ d).trans hl) _)
  rw [S.step_slots,x,abs_le]
  unfold x
  rw [← Nat.cast_sum]
  constructor
  · rw [neg_le_sub_iff_le_add]
    norm_cast
    rw [← Nat.mul_assoc]
    omega
  · rw [sub_le_iff_le_add]
    norm_cast
    rw [← Nat.mul_assoc]
    omega

theorem bounded : S.Bounded s.x (finrank K W) (S.loss*d:ℕ) := by
  refine ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,?_,h.discrepancy⟩
  intro l i
  rw [x,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ (s.size l i:ℝ)),Nat.cast_le]
  exact rk_domain (s.level l i)

theorem bound [Nonempty ι] (H : Finset ι) :
    |(rk (s.pick H):ℝ) - S.weight H * finrank K W| ≤ ((S.penalty*d:ℕ):ℝ) := by
  have hp := partial_bound s.E h.projections H
  have ht := total_bound s.E h.projections h.total
  have hx (i : ι) : s.x 0 i = (rk (s.E i):ℝ) := by simp [x]
  simp only [← hx] at hp ht
  apply (h.bounded.selection H hp ht).trans
  apply le_of_eq
  unfold penalty
  push_cast
  ring

end Good
end System
end
end RankAlgebraic.Recurrence
