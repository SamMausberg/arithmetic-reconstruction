import Arithmetic.Readers.StorageTable
import Arithmetic.Readers.StorageBinary
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Two independent tests given by rejecting, specifying a single letter,
or accepting any letter. Rejected outcomes are omitted from the table.
An unrestricted outcome is encoded by 'none'.
-/
noncomputable section
open Real
namespace ExactStorage

lemma twice_sqrt_le {x y : ℝ} (h : 0 ≤ x + y) : 2 * √(x*y) ≤ x+y := by
  suffices √(x*y) ≤ (x+y)/2 by linarith
  apply (sqrt_le_iff).mpr
  exact ⟨by linarith only [h], by nlinarith only [sq_nonneg (x-y)]⟩

lemma sqrt_balance {s t u v : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    √(s*t) + √(u*v) ≤ √((s+v)*(t+u)) := by
  have p := twice_sqrt_le (x := s*u) (y := v*t) (by positivity)
  rw [show s*u*(v*t) = s*t*(u*v) by ring, sqrt_mul (mul_nonneg hs ht)] at p
  apply le_sqrt_of_sq_le
  nlinarith only [p, sq_sqrt (mul_nonneg hs ht), sq_sqrt (mul_nonneg hu hv)]

lemma binary_cost {s t u v a b c d : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (p : s+v ≤ a*b) (q : t+u ≤ c*d) :
    s+t + 2*√(s*t) + (u+v) + 2*√(u*v) ≤ (a+c)*(b+d) := by
  have f := (sqrt_balance hs ht hu hv).trans
    (sqrt_le_sqrt (mul_le_mul p q (add_nonneg ht hu) (mul_nonneg ha hb)))
  have g := twice_sqrt_le (x := a*d) (y := c*b) (by positivity)
  rw [show a*d*(c*b) = a*b*(c*d) by ring] at g
  linarith only [f,g,p,q]

variable {A : Type*} [Fintype A]

/-- r and s are the masses of non-rejecting instructions. The table
contains only visits, classified by both instructions and by letter. -/
structure ValidTable (r s : Option A → ℝ) (f : Option A × Option A → A → ℝ) : Prop where
  left_nonneg : ∀ i, 0 ≤ r i
  right_nonneg : ∀ j, 0 ≤ s j
  nonneg : ∀ x a, 0 ≤ f x a
  prod : ∀ i j, mass (f (i,j)) ≤ r i * s j
  left : ∀ a j b, b ≠ a → f (some a,j) b = 0
  right : ∀ i a b, b ≠ a → f (i,some a) b = 0

namespace ValidTable
variable {r s : Option A → ℝ} {f : Option A × Option A → A → ℝ}
variable (T : ValidTable r s f)
include T

lemma joint_nonneg (a : A) : 0 ≤ jointLaw f a :=
  Finset.sum_nonneg fun x _ => T.nonneg x a

lemma two_joint {x y : A} (h : ∀ g : A → ℝ, (∑ a, g a) = g x + g y) :
    jointLaw f x + f (none,none) y ≤
      (r none + r (some x)) * (s none + s (some x)) := by
  have p : f (none,none) x + f (none,none) y ≤ r none * s none := by
    simpa only [mass, h] using T.prod none none
  have q (i j) := (le_mass (T.nonneg (i,j)) x).trans (T.prod i j)
  have row (i) : (∑ j : Option A, f (i,j) x) = f (i,none) x + f (i,some x) x := by
    rw [Fintype.sum_option, Fintype.sum_eq_single x]
    exact fun b hb => T.right i b x (Ne.symm hb)
  have col (j) : (∑ i : A, f (some i,j) x) = f (some x,j) x := by
    rw [Fintype.sum_eq_single x]
    exact fun b hb => T.left b j x (Ne.symm hb)
  unfold jointLaw
  rw [Fintype.sum_prod_type]
  simp only [row]
  rw [Fintype.sum_option, Finset.sum_add_distrib, col, col]
  linarith only [p, q none (some x), q (some x) none, q (some x) (some x)]

lemma binary (hq : Fintype.card A = 2) :
    mass (jointLaw f) * log (Fintype.card A) + ent (jointLaw f) +
      2 * ent (f (none,none)) ≤
    (mass r + r none) * (mass s + s none) * log (Fintype.card A) := by
  obtain ⟨x,y,_,h⟩ := two_letters hq
  have h' (g : A → ℝ) : (∑ a, g a) = g y + g x := by rw [h,add_comm]
  have rn (a) := add_nonneg (T.left_nonneg none) (T.left_nonneg (some a))
  have sn (a) := add_nonneg (T.right_nonneg none) (T.right_nonneg (some a))
  have b := binary_cost (T.joint_nonneg x) (T.joint_nonneg y)
    (T.nonneg (none,none) x) (T.nonneg (none,none) y)
    (rn x) (sn x) (rn y) (sn y) (T.two_joint h) (T.two_joint h')
  have e1 := binary_ent h T.joint_nonneg
  have e2 := binary_ent h (T.nonneg (none,none))
  have e3 := ent_le_card (T.nonneg (none,none))
  have p := mul_le_mul_of_nonneg_right b (log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
  simp only [mass, hq, Nat.cast_ofNat, Fintype.sum_option, h] at e3 ⊢
  linarith only [p,e1,e2,e3]

lemma entropy_fixed :
    (∑ z, ent (f z)) = ent (f (none,none)) := by
  rw [Fintype.sum_eq_single (none,none)]
  rintro ⟨i,j⟩ h
  cases i with
  | some a => exact ent_single a (T.left a j)
  | none =>
    cases j with
    | some a => exact ent_single a (T.right none a)
    | none => exact (h rfl).elim

lemma entropy_row (hq : 0 ≤ log (Fintype.card A)) :
    (∑ i, ent (rowLaw f i)) ≤ r none * mass s * log (Fintype.card A) := by
  rw [Fintype.sum_eq_single none]
  · have hn (a) : 0 ≤ rowLaw f none a :=
      Finset.sum_nonneg (fun j _ => T.nonneg (none,j) a)
    apply (ent_le_card hn).trans
    rw [mass_rowLaw]
    exact mul_le_mul_of_nonneg_right (rowMass_le T.prod none) hq
  · rintro (_|a) h
    · exact (h rfl).elim
    exact ent_single a fun b hb => Finset.sum_eq_zero fun j _ => T.left a j b hb

lemma entropy_col (hq : 0 ≤ log (Fintype.card A)) :
    (∑ j, ent (colLaw f j)) ≤ mass r * s none * log (Fintype.card A) := by
  rw [Fintype.sum_eq_single none]
  · have hn (a) : 0 ≤ colLaw f none a :=
      Finset.sum_nonneg (fun i _ => T.nonneg (i,none) a)
    apply (ent_le_card hn).trans
    rw [mass_colLaw]
    exact mul_le_mul_of_nonneg_right (colMass_le T.prod none) hq
  · rintro (_|a) h
    · exact (h rfl).elim
    exact ent_single a fun b hb => Finset.sum_eq_zero fun i _ => T.right i a b hb

lemma large (hq : 3 ≤ Fintype.card A) :
    mass (jointLaw f) * log (Fintype.card A) + ent (jointLaw f) +
      2 * ent (f (none,none)) ≤
    (mass r + r none) * (mass s + s none) * log (Fintype.card A) := by
  have h1 : 1 ≤ log (Fintype.card A) := by
    have t : (3 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hq
    rw [le_log_iff_exp_le (by linarith only [t])]
    linarith only [t, exp_one_lt_d9]
  have h0 : 0 ≤ log (Fintype.card A) := zero_le_one.trans h1
  have a := ent_table_submod T.nonneg
  rw [T.entropy_fixed] at a
  have b := ent_table_gap (fun x => mass_nonneg (T.nonneg x))
    T.left_nonneg T.right_nonneg T.prod
  have c := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (mass_le_prod (p := fun x => mass (f x)) T.prod))
  have d := (ent_le_card (T.nonneg (none,none))).trans
    (mul_le_mul_of_nonneg_right (T.prod none none) h0)
  rw [mass_joint]
  linarith only [a,b,c,d,T.entropy_row h0,T.entropy_col h0]

/-- The weighted test inequality for every alphabet with at least two symbols. -/
theorem cost (hq : 2 ≤ Fintype.card A) :
    mass (jointLaw f) * log (Fintype.card A) + ent (jointLaw f) +
      2 * ent (f (none,none)) ≤
    (mass r + r none) * (mass s + s none) * log (Fintype.card A) := by
  rcases hq.eq_or_lt with h|h
  · exact T.binary h.symm
  · exact T.large h

end ValidTable
end ExactStorage
end
