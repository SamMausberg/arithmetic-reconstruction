import Arithmetic.Rank.Algebraic.RankAlgebraicRanks
import Arithmetic.Rank.Algebraic.RankAlgebraicSelection

/-!
A rank system for a prescribed positive recurrence. Each row i has
one slot for every edge from i. Local shifts Tᵢ make support errors
independent of the length of a power. Error d bounds the rank of
each individual violated equation.
-/
namespace RankAlgebraic.Recurrence
open RankGap.Transfer Module LinearMap
noncomputable section
open scoped Classical

variable {ι K W : Type*} [Fintype ι] [Field K] [AddCommGroup W] [Module K W]

abbrev Slot (S : Recurrence ι) (i : ι) := Σ j, Fin (S.M i j)

def width (S : Recurrence ι) (i : ι) := Fintype.card (S.Slot i)

structure System (S : Recurrence ι) (K W : Type*) [Field K] [AddCommGroup W] [Module K W] where
  E : ι → End K W
  T : ι → End K W
  U : ∀ i, S.Slot i → End K W
  J : ∀ i, S.Slot i → End K W
  A : ∀ i, S.Slot i → End K W
  B : ∀ i, S.Slot i → End K W

namespace System
variable {S : Recurrence ι} (s : S.System K W)

structure Good (d : ℕ) : Prop where
  total : Near (∑ i, s.E i) 1 d
  projections : ∀ i j, Near (s.E i * s.E j) (if i = j then s.E i else 0) d
  domain : ∀ i, Near (s.T i) (s.T i * s.E i) d
  cover : ∀ i, Near (s.E i) (∑ a, s.U i a * s.J i a) d
  supported : ∀ i a, Near (s.E i * s.U i a) (s.U i a) d
  forward : ∀ i a, Near (s.U i a) (s.A i a * s.T a.1) d
  backward : ∀ i a b, Near (s.B i a * s.U i b) (if a = b then s.T b.1 else 0) d
  commute : ∀ i a, Near (s.T i * s.U i a) (s.U i a * s.T a.1) d

def level (l : ℕ) (i : ι) := s.T i ^ l * s.E i
def size (l : ℕ) (i : ι) := rk (s.level l i)

@[simp] theorem size_start (i : ι) : s.size 0 i = rk (s.E i) := by simp [size,level]

namespace Good
variable [FiniteDimensional K W] {s} {d : ℕ} (h : s.Good d)
include h

theorem row_upper (l : ℕ) (i : ι) (a : S.Slot i) :
    rk (s.T i ^ l * s.U i a) ≤ s.size (l+1) a.1 + (l+2)*d := by
  have h₁ := near_power (h.commute i a) l
  have h₂ := (h.forward i a).right (s.T a.1 ^ l)
  rw [mul_assoc,← pow_succ'] at h₂
  have h₃ := ((h.domain a.1).left (s.T a.1 ^ l)).left (s.A i a)
  rw [← mul_assoc _ (s.T a.1) (s.E a.1),← pow_succ] at h₃
  have he := (h₁.trans h₂).trans h₃
  refine he.rank.trans (Nat.add_le_add (rk_mul_right _ _) ?_)
  rw [Nat.add_mul]
  omega

theorem upper (l : ℕ) (i : ι) :
    s.size l i ≤ (∑ a : S.Slot i, s.size (l+1) a.1) +
      (S.width i * ((l+2)*d) + d) := by
  have hc := (h.cover i).left (s.T i ^ l)
  rw [Finset.mul_sum] at hc
  refine hc.rank.trans ?_
  have hr (a : S.Slot i) :
      rk (s.T i^l * (s.U i a*s.J i a)) ≤ s.size (l+1) a.1 + (l+2)*d := by
    rw [← mul_assoc]
    exact (rk_mul_left _ _).trans (h.row_upper l i a)
  have hh := (rk_sum Finset.univ (fun a => s.T i^l * (s.U i a*s.J i a))).trans
    (Finset.sum_le_sum (fun a _ => hr a))
  simpa only [width,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Nat.add_assoc] using Nat.add_le_add_right hh d

theorem row_lower (l : ℕ) (i : ι) (a b : S.Slot i) :
    Near (s.B i a * s.level l i * (s.U i b * s.E b.1))
      (if a = b then s.level (l+1) a.1 else 0) ((l+2)*d) := by
  have h₁ := (h.supported i b).left (s.T i ^ l)
  rw [←mul_assoc] at h₁
  have h₂ := near_power (h.commute i b) l
  have h₃ := (h₁.trans h₂).left (s.B i a)
  rw [←mul_assoc _ (s.U i b) _] at h₃
  have h₄ := (h.backward i a b).right (s.T b.1 ^ l)
  have he := (h₃.trans h₄).right (s.E b.1)
  have hD : d + l*d + d = (l+2)*d := by rw [Nat.add_mul]; omega
  rw [hD] at he
  by_cases hab : a = b
  · subst a
    simpa only [if_true,level,pow_succ',mul_assoc] using he
  · simpa only [if_neg hab,zero_mul,level,mul_assoc] using he

theorem lower (l : ℕ) (i : ι) :
    (∑ a : S.Slot i, s.size (l+1) a.1) ≤
      s.size l i + S.width i * (S.width i * ((l+2)*d)) :=
  factor_lower (s.B i) (fun b => s.U i b * s.E b.1)
    (fun a => s.level (l+1) a.1) (s.level l i) (by
      intro a b
      by_cases hab : a = b <;> simpa only [hab,if_true,if_false] using h.row_lower l i a b)

end Good
end System
end
end RankAlgebraic.Recurrence
