import Arithmetic.Rank.Profiles.RootReflection

/-! Combining two opposite corners on a common space. -/
namespace RankGap.Decoder
open Module Transfer
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {p : End K V} {e f : ℕ}

/-- The two subspaces are used concurrently, each at its original dimension. -/
structure Split (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  p : End K V
  pid : p*p=p
  R : Reversal p

namespace Split
variable (s : Split K V)

def q := 1 - s.p

theorem pp : s.p * s.p = s.p := s.pid
theorem pq : s.p * s.q = 0 := by rw [q, mul_sub, mul_one, s.pp, sub_self]
theorem qp : s.q * s.p = 0 := by rw [q, sub_mul, one_mul, s.pp, sub_self]
theorem qq : s.q * s.q = s.q := by
  change s.q * (1-s.p) = s.q
  rw [mul_sub, mul_one, s.qp, sub_zero]

theorem pqsum : s.p + s.q = 1 := add_sub_cancel _ _

def join (a b : End K V) : End K V :=
  s.p * a * s.p + s.R.rev (s.q * b * s.q)

theorem join_eq (a b : End K V) :
    s.join a b = s.p * a * s.p + s.q * s.R.rev b * s.q := by
  unfold join
  rw [s.R.mul, s.R.mul, show s.R.rev s.q = s.q from s.R.fix_compl, mul_assoc s.q]

@[simp] theorem join_zero : s.join 0 0 = 0 := by simp [join]

@[simp] theorem join_one : s.join 1 1 = 1 := by
  rw [s.join_eq, s.R.unital, mul_one, mul_one, s.pp, s.qq, s.pqsum]

theorem join_neg (a b : End K V) : s.join (-a) (-b) = -s.join a b := by
  simp [join, add_comm]

theorem join_sum {ι : Type*} (I : Finset ι) (a b : ι → End K V) :
    s.join (∑ i ∈ I, a i) (∑ i ∈ I, b i) = ∑ i ∈ I, s.join (a i) (b i) := by
  simp only [join, Finset.mul_sum, Finset.sum_mul, map_sum, Finset.sum_add_distrib]

theorem join_row (a b : End K V) : s.join (a*s.p) (s.q*b) = s.join a b := by
  simp only [join, mul_assoc, s.pp, ← mul_assoc s.q s.q, s.qq]

theorem join_col (a b : End K V) : s.join (s.p*a) (b*s.q) = s.join a b := by
  simp only [join, ← mul_assoc, s.pp, mul_assoc _ s.q s.q, s.qq]

theorem join_mul (a b c d : End K V) :
    s.join a b * s.join c d = s.join (a*s.p*c) (d*s.q*b) := by
  rw [s.join_eq, s.join_eq, s.join_eq, s.R.mul, s.R.mul,
    show s.R.rev s.q = s.q from s.R.fix_compl, add_mul, mul_add, mul_add]
  simp only [mul_assoc, ← mul_assoc s.p s.p, ← mul_assoc s.q s.q,
    ← mul_assoc s.p s.q, ← mul_assoc s.q s.p, s.pp, s.qq, s.pq, s.qp, zero_mul,
    mul_zero, add_zero, zero_add]

variable [FiniteDimensional K V]
theorem join_near {a b a' b' : End K V} (ha : Near a a' e) (hb : Near b b' f) :
    Near (s.join a b) (s.join a' b') (e+f) :=
  ((ha.left _).right _).add (s.R.near ((hb.left _).right _))

theorem join_le (a b : End K V) :
    rk (s.join a b) ≤ rk (s.p * a * s.p) + rk (s.q * b * s.q) :=
  (rk_add _ _).trans (Nat.add_le_add_left (s.R.bound _) _)

theorem join_prod_near {a b : End K V} (c d : End K V) (ha : rk (a*s.q) ≤ e)
    (hb : rk (s.p*b) ≤ f) :
    Near (s.join a b * s.join c d) (s.join (a*c) (d*b)) (e+f) := by
  rw [s.join_mul]
  apply s.join_near
  · apply Near.right
    rw [Near, rk_symm, show a - a*s.p = a*s.q by rw [q, mul_sub, mul_one]]
    exact ha
  · rw [mul_assoc]
    apply Near.left
    rw [Near, rk_symm, show b - s.q*b = s.p*b by rw [q, sub_mul, one_mul, sub_sub_cancel]]
    exact hb

end Split

variable [FiniteDimensional K V]
theorem sum_near {ι : Type*} (I : Finset ι) {a b : ι → End K V}
    (h : ∀ i, Near (a i) (b i) e) :
    Near (∑ i ∈ I, a i) (∑ i ∈ I, b i) (I.card * e) := by
  rw [Near, ← Finset.sum_sub_distrib]
  have h₁ := rk_sum I (fun i ↦ a i - b i)
  refine h₁.trans ?_
  simpa only [Finset.sum_const, smul_eq_mul] using
    (Finset.sum_le_sum (s := I) (f := fun i ↦ rk (a i - b i)) (g := fun _ ↦ e)
      (fun i _ ↦ (h i).bound))

theorem opposite_rank {p q f g : End K V}
    (hf : p*f=f) (hf' : f*p=f) (hg : p*g=0) (hg' : g*p=0)
    (h₂ : g*q=g) (h₃ : f*q=0) :
    rk (f+g) = rk f + rk g := by
  have add : LinearMap.range (f+g) = LinearMap.range f ⊔ LinearMap.range g := by
    refine le_antisymm (LinearMap.range_add_le _ _) (sup_le ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      refine ⟨p x, ?_⟩
      change (f*p) x + (g*p) x = f x
      rw [hf', hg', LinearMap.zero_apply, add_zero]
    · rintro _ ⟨x, rfl⟩
      refine ⟨q x, ?_⟩
      change (f*q) x + (g*q) x = g x
      rw [h₃, h₂, LinearMap.zero_apply, zero_add]
  have disj : Disjoint (LinearMap.range f) (LinearMap.range g) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have he : (p*g) y = (p*f) x := congrArg p hy
    rw [hg, hf, LinearMap.zero_apply] at he
    exact he.symm
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  rw [disj.eq_bot, finrank_bot, add_zero, ← add] at hdim
  exact hdim

theorem Split.join_rank (s : Split K V) (a b : End K V) :
    rk (s.join a b) ≤ rk (s.p * a * s.p + s.q * b * s.q) := by
  refine (s.join_le a b).trans_eq (opposite_rank (p := s.p) (q := s.q) ?_ ?_ ?_ ?_ ?_ ?_).symm
  all_goals simp only [mul_assoc, ← mul_assoc s.p s.p,
    ← mul_assoc s.p s.q, s.pp, s.qq, s.pq, s.qp, zero_mul, mul_zero]

end
end RankGap.Decoder
