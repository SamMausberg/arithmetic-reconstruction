import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A signed measure on a finite binary space, tested on affine sets
of codimension at most two.  The normalization bounds the absolute
mass of each such set by 1/2.  All transforms are unnormalized.
-/

namespace TwoEquations
open Finset

/-- A supporting plane bound for the two sides of a frequency split. -/
theorem tangent {t u v a b : ℝ}
    (ht : 0 ≤ t) (hth : 2*t ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u+v ≤ 2-2*t) (hl : 3*u+v ≤ 4-2*t) (hr : u+3*v ≤ 4+2*t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*(a*u+b*v) ≤ 2 + (1-t)*a^2 + (1+t)*b^2 := by
  have p0 : 0 ≤ (a-1)^2 + (b-1)^2 := by positivity
  have p1 : 0 ≤ (a-2)^2 + 3*b^2 := by positivity
  have p2 : 0 ≤ 3*a^2 + 5*(b-6/5)^2 + 4/5 := by positivity
  rcases le_total b a with ba | ab
  · rcases le_total a (3*b) with ha3 | ha3
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ha3) (sub_nonneg.mpr hs),
        mul_nonneg (sub_nonneg.mpr ba) (sub_nonneg.mpr hl),
        mul_nonneg (sub_nonneg.mpr hth) p0, mul_nonneg ht p1]
    · have p3 : 0 ≤ (a-4/3)^2 + b^2 + 2/9 := by positivity
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr hl),
        mul_nonneg (sub_nonneg.mpr ha3) hv,
        mul_nonneg (sub_nonneg.mpr hth) p3, mul_nonneg ht p1]
  · rcases le_total (4*t) 1 with h4 | h4
    · rcases le_total b (3*a) with hb3 | hb3
      · nlinarith only [mul_nonneg (sub_nonneg.mpr hb3) (sub_nonneg.mpr hs),
          mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr hr),
          mul_nonneg (sub_nonneg.mpr h4) p0, mul_nonneg ht p2]
      · have p3 : 0 ≤ (b-4/3)^2 + a^2 + 2/9 := by positivity
        nlinarith only [mul_nonneg hb (sub_nonneg.mpr hr),
          mul_nonneg (sub_nonneg.mpr hb3) hu,
          mul_nonneg (sub_nonneg.mpr h4) p3, mul_nonneg ht p2]
    · have p4 : 0 ≤ a^2 + 3*(b-2/3)^2 + 8/3 := by positivity
      nlinarith only [mul_nonneg hb (sub_nonneg.mpr hs),
        mul_nonneg (sub_nonneg.mpr ab) hu,
        mul_nonneg (sub_nonneg.mpr hth) p2,
        mul_nonneg (sub_nonneg.mpr h4) p4]

theorem pair_bound {t m u v : ℝ} (ht : 0 ≤ t) (hth : 2*t ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : m+t ≤ 1)
    (hs : u+v ≤ 2*m) (hl : u ≤ 2-m-t) (hr : v ≤ 2-m+t) :
    u^2/(1-t) + v^2/(1+t) ≤ 2 := by
  have h1 : 0 < 1-t := by linarith
  have h2 : 0 < 1+t := by linarith
  have h := tangent ht hth hu hv (by linarith) (by linarith) (by linarith)
    (div_nonneg hu h1.le) (div_nonneg hv h2.le)
  have e1 : (1-t)*(u/(1-t))^2 = u^2/(1-t) := by field_simp
  have e2 : (1+t)*(v/(1+t))^2 = v^2/(1+t) := by field_simp
  rw [e1, e2, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sq, ← sq] at h
  nlinarith

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Algebraic properties needed of a binary character table. -/
structure Table (X : Type*) [Fintype X] [DecidableEq X] where
  row : X → X → ℝ
  zero : X
  unit : ∀ x, row zero x = 1
  sign : ∀ a x, row a x = 1 ∨ row a x = -1
  mean : ∀ a, a ≠ zero → ∑ x, row a x = 0
  closed : ∀ a b, ∃ c, ∀ x, row c x = row a x * row b x
  orth : ∀ x y, ∑ b, row b x * row b y = if x = y then (Fintype.card X : ℝ) else 0

noncomputable def wsum (T : Table X) (d : X → ℝ) (a : X) : ℝ := ∑ x, T.row a x * d x

/-- The test at a sign pair is four times the signed mass of the fibre. -/
def Passes (T : Table X) (d : X → ℝ) : Prop :=
  ∀ (a b : X) (i j : ℝ), (i = 1 ∨ i = -1) → (j = 1 ∨ j = -1) →
  |∑ x, d x * (1 + i * T.row a x) * (1 + j * T.row b x)| ≤ 2

theorem parseval (T : Table X) (d : X → ℝ) :
    ∑ b, (wsum T d b)^2 = (Fintype.card X : ℝ) * ∑ x, (d x)^2 := by
  calc
    _ = ∑ b, ∑ x, ∑ y, (T.row b x * T.row b y) * (d x * d y) := by
      apply sum_congr rfl
      intro b _
      unfold wsum
      rw [sq, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = ∑ x, ∑ y, (∑ b, T.row b x * T.row b y) * (d x * d y) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (sum_mul _ _ _).symm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      simp [T.orth, ite_mul, sq]

theorem weighted (T : Table X) (d ψ : X → ℝ) (t : ℝ)
    (hp : ∀ x, ψ x = 1 ∨ ψ x = -1) (hbal : ∑ x, ψ x = 0)
    (ht : 0 ≤ t) (hth : 2*t ≤ 1)
    (hh : ∀ b,
       (wsum T (fun x => d x * (1 + ψ x)) b)^2 / (1-t) +
       (wsum T (fun x => d x * (1 - ψ x)) b)^2 / (1+t) ≤ 2) :
    2 * (∑ x, |d x|)^2 ≤ (Fintype.card X : ℝ) := by
  have hn : 0 < (Fintype.card X : ℝ) := by
    haveI : Nonempty X := ⟨T.zero⟩
    positivity
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 1 + t := by linarith
  let w := fun x => 1 - t * ψ x
  let g := fun x => (d x * (1 + ψ x))^2 / (1-t) + (d x * (1 - ψ x))^2 / (1+t)
  have wg (x : X) : (2*|d x|)^2 = w x * g x := by
    rw [mul_pow, sq_abs]
    unfold w g
    rcases hp x with e|e <;> rw [e] <;> field_simp <;> ring
  have cw : (∑ x, w x) = (Fintype.card X : ℝ) := by
    unfold w
    rw [sum_sub_distrib, ← mul_sum, hbal]
    simp
  have gw (x : X) : 0 ≤ w x := by
    unfold w
    rcases hp x with e|e <;> rw [e] <;> linarith
  have gg (x : X) : 0 ≤ g x := by unfold g; positivity
  have cg : ∑ x, g x ≤ 2 := by
    have h := sum_le_sum (s := univ) (fun b _ => hh b)
    rw [sum_add_distrib, ← sum_div, ← sum_div, parseval, parseval] at h
    simp only [sum_const, card_univ, nsmul_eq_mul] at h
    apply le_of_mul_le_mul_left _ hn
    unfold g
    rw [sum_add_distrib, ← sum_div, ← sum_div, mul_add]
    rw [mul_div_assoc, mul_div_assoc] at h
    exact h
  have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul (r := fun x => 2*|d x|)
    (f := w) (g := g) univ (fun x _ => gw x) (fun x _ => gg x) (fun x _ => wg x)
  rw [← mul_sum, cw] at cs
  nlinarith only [cs, mul_le_mul_of_nonneg_left cg hn.le]

theorem split_pair {p q m : ℝ} (hp : |p+q| ≤ 2*m) (hm : |p-q| ≤ 2*m) :
    |p|+|q| ≤ 2*m := by
  rw [abs_le] at hp hm
  rcases le_total 0 p with a | a <;> rcases le_total 0 q with b | b
  · rw [abs_of_nonneg a, abs_of_nonneg b]
    exact hp.2
  · rw [abs_of_nonneg a, abs_of_nonpos b]
    linarith
  · rw [abs_of_nonpos a, abs_of_nonneg b]
    linarith
  · rw [abs_of_nonpos a, abs_of_nonpos b]
    linarith

theorem two_signs {t a : ℝ} (hu : |t + 1*a| ≤ 2) (hl : |t + (-1)*a| ≤ 2) :
    |t| + |a| ≤ 2 := by
  have hp : |t+a| ≤ 2*1 := by simpa using hu
  have hm : |t-a| ≤ 2*1 := by simpa [sub_eq_add_neg] using hl
  simpa using split_pair hp hm

/-- The four cells of a pair of binary observations bound the two
transform coefficients after splitting at a largest coefficient. -/
theorem at_maximum (T : Table X) (d : X → ℝ) (good : Passes T d)
    (a : X) (ha : a ≠ T.zero) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (mx : ∀ b, |wsum T d b| ≤ s * wsum T d a)
    (ht : 0 ≤ ∑ x, d x) (hth : 2*(∑ x, d x) ≤ 1) :
    2 * (∑ x, |d x|)^2 ≤ (Fintype.card X : ℝ) := by
  let ψ := fun x => s * T.row a x
  let m := s * wsum T d a
  let t := ∑ x, d x
  have hp (x : X) : ψ x = 1 ∨ ψ x = -1 := by
    unfold ψ
    rcases hs with h | h <;> rcases T.sign a x with e | e <;> simp [h,e]
  have hbal : ∑ x, ψ x = 0 := by
    unfold ψ
    rw [← mul_sum, T.mean a ha, mul_zero]
  apply weighted T d ψ t hp hbal ht hth
  intro b
  let p := wsum T (fun x => d x * (1 + ψ x)) b
  let q := wsum T (fun x => d x * (1 - ψ x)) b
  have hpq : p + q = 2 * wsum T d b := by
    unfold p q wsum
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  obtain ⟨c,hc⟩ := T.closed a b
  have hpq' : p - q = 2*s * wsum T d c := by
    unfold p q wsum ψ
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [hc]
    ring
  have small : |p|+|q| ≤ 2*m := by
    apply split_pair
    · rw [hpq, abs_mul, abs_of_pos (by linarith : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (mx b) (by linarith)
    · have h2s : |2*s| = 2 := by
        rcases hs with h | h <;> rw [h] <;> simp
      rw [hpq', abs_mul, h2s]
      exact mul_le_mul_of_nonneg_left (mx c) (by linarith)
  have left (j : ℝ) (hj : j = 1 ∨ j = -1) : |t + m + j*p| ≤ 2 := by
    have h := good a b s j hs hj
    convert h using 2
    unfold t m p wsum ψ
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have right (j : ℝ) (hj : j = 1 ∨ j = -1) : |t - m + j*q| ≤ 2 := by
    have hs' : -s = 1 ∨ -s = -1 := by rcases hs with e | e <;> simp [e]
    have h := good a b (-s) j hs' hj
    convert h using 2
    unfold t m q wsum ψ
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hl := two_signs (left 1 (Or.inl rfl)) (left (-1) (Or.inr rfl))
  have hr := two_signs (right 1 (Or.inl rfl)) (right (-1) (Or.inr rfl))
  have hm : m+t ≤ 1 := by
    have h := good a T.zero s 1 hs (Or.inl rfl)
    have e : 2*(m+t) = ∑ x, d x * (1+s*T.row a x)*(1+1*T.row T.zero x) := by
      unfold m t wsum
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [T.unit]
      ring
    rw [← e] at h
    linarith [(abs_le.mp h).2]
  have h := pair_bound ht hth (abs_nonneg p) (abs_nonneg q) hm small
    (by linarith [le_abs_self (t+m)]) (by linarith [neg_le_abs (t-m)])
  rw [sq_abs, sq_abs] at h
  exact h

theorem nonnegative_sum (T : Table X) (d : X → ℝ) (good : Passes T d)
    (ht : 0 ≤ ∑ x, d x) :
    2 * (∑ x, |d x|)^2 ≤ (Fintype.card X : ℝ) := by
  haveI : Nonempty X := ⟨T.zero⟩
  have hth : 2*(∑ x, d x) ≤ 1 := by
    have h := good T.zero T.zero 1 1 (Or.inl rfl) (Or.inl rfl)
    simp only [T.unit, one_mul, ← sum_mul] at h
    linarith [(abs_le.mp h).2]
  obtain ⟨a,_,mx⟩ := exists_max_image univ (fun b => |wsum T d b|) univ_nonempty
  by_cases ha : a = T.zero
  · have he : wsum T d a = ∑ x, d x := by simp [ha, wsum, T.unit]
    have hbound (b : X) : (wsum T d b)^2 ≤ 1/4 := by
      have hb := mx b (mem_univ b)
      rw [he, abs_of_nonneg ht] at hb
      have hp := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hp
      nlinarith
    have hn : 0 < (Fintype.card X : ℝ) := by positivity
    have hs := sum_le_sum (s := univ) fun b _ => hbound b
    rw [parseval] at hs
    simp only [sum_const, card_univ, nsmul_eq_mul] at hs
    have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul (r := fun x => |d x|)
      (f := fun _ => (1:ℝ)) (g := fun x => (d x)^2) univ
      (fun _ _ => by linarith) (fun _ _ => sq_nonneg _) (by
        intro x _
        rw [sq_abs, one_mul])
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at cs
    linarith
  · rcases le_total 0 (wsum T d a) with h | h
    · apply at_maximum T d good a ha 1 (Or.inl rfl) _ ht hth
      intro b
      rw [one_mul, ← abs_of_nonneg h]
      exact mx b (mem_univ b)
    · apply at_maximum T d good a ha (-1) (Or.inr rfl) _ ht hth
      intro b
      rw [neg_one_mul, ← abs_of_nonpos h]
      exact mx b (mem_univ b)

/-- No balance assumption on the signed measure.  The square of its
total absolute mass is at most half the size of the space. -/
theorem discrepancy (T : Table X) (d : X → ℝ) (good : Passes T d) :
    2 * (∑ x, |d x|)^2 ≤ (Fintype.card X : ℝ) := by
  rcases le_total 0 (∑ x, d x) with h | h
  · exact nonnegative_sum T d good h
  · have g : Passes T (fun x => -d x) := by
      intro a b i j hi hj
      simp only [neg_mul, sum_neg_distrib, abs_neg]
      exact good a b i j hi hj
    have ht : 0 ≤ ∑ x, -d x := by rw [sum_neg_distrib]; exact neg_nonneg.mpr h
    simpa using nonnegative_sum T (fun x => -d x) g ht


abbrev Bits (m : ℕ) := Fin m → Bool

variable {m : ℕ}
def zbits (m : ℕ) : Bits m := fun _ => false
def plus (x y : Bits m) : Bits m := fun i => xor (x i) (y i)

noncomputable def entry (b c : Bool) : ℝ := if b && c then -1 else 1
noncomputable def walsh (a x : Bits m) : ℝ := ∏ i, entry (a i) (x i)

theorem ws (a x : Bits m) : walsh a x = walsh x a := by
  apply prod_congr rfl
  intro i _
  unfold entry
  cases a i <;> cases x i <;> rfl

theorem wm (a b x : Bits m) : walsh (plus a b) x = walsh a x * walsh b x := by
  unfold walsh
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold entry plus
  cases a i <;> cases b i <;> cases x i <;> simp

theorem wz (x : Bits m) : walsh (zbits m) x = 1 := by
  simp [walsh, zbits, entry]

theorem pz (x y : Bits m) : plus x y = zbits m ↔ x = y := by
  constructor
  · intro h
    funext i
    have hh := congrFun h i
    unfold zbits plus at hh
    cases e : x i <;> cases f : y i <;> simp_all
  · rintro rfl
    funext i
    unfold zbits plus
    cases x i <;> rfl

theorem wmean (a : Bits m) (ha : a ≠ zbits m) : ∑ x, walsh a x = 0 := by
  classical
  have hex : ∃ i, a i = true := by
    by_contra hc
    apply ha
    funext i
    cases e : a i with
    | false => rfl
    | true => exact False.elim (hc ⟨i,e⟩)
  obtain ⟨i,hi⟩ := hex
  let e : Bits m := fun j => decide (j = i)
  have h1 : walsh a e = -1 := by
    unfold walsh
    rw [prod_eq_single i]
    · simp [entry, e, hi]
    · intro j _ hji
      simp [entry, e, hji]
    · simp
  have hinv : Function.Involutive (plus e) := by
    intro x
    funext j
    unfold plus
    cases e j <;> cases x j <;> rfl
  let perm : Bits m ≃ Bits m := ⟨plus e, plus e, hinv, hinv⟩
  have hs : (∑ x, walsh a x) = ∑ x, -walsh a x := by
    apply Fintype.sum_equiv perm
    intro x
    change walsh a x = -walsh a (plus e x)
    rw [ws a (plus e x), wm, ws e a, h1, ws x a]
    ring
  rw [sum_neg_distrib] at hs
  linarith

noncomputable def cube (m : ℕ) : Table (Bits m) where
  row := walsh
  zero := zbits m
  unit := wz
  sign := by
    intro a x
    have h := wm a a x
    rw [(pz a a).2 rfl, wz] at h
    have h' : (walsh a x - 1) * (walsh a x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h' with he | he
    · left; linarith
    · right; linarith
  mean := wmean
  closed := fun a b => ⟨plus a b, wm a b⟩
  orth := by
    intro x y
    have h (a : Bits m) : walsh a x * walsh a y = walsh (plus x y) a := by
      rw [ws a x, ws a y, wm]
    simp_rw [h]
    by_cases e : x = y
    · rw [if_pos e, (pz x y).2 e]
      simp [wz]
    · rw [if_neg e]
      exact wmean _ (fun he => e ((pz x y).1 he))

theorem cube_bound (d : Bits m → ℝ) (good : Passes (cube m) d) :
    2 * (∑ x, |d x|)^2 ≤ (Fintype.card (Bits m) : ℝ) :=
  discrepancy (cube m) d good


/-- Each observation specifies a value of a binary character. An
inconsistent pair has empty fibre, and a repeated pair is allowed. -/
noncomputable def fibre (m : ℕ) (a b : Bits m) (i j : ℝ) : Finset (Bits m) := by
  classical
  exact univ.filter (fun x => walsh a x = i ∧ walsh b x = j)

theorem four_cells (d : Bits m → ℝ) (a b : Bits m) (i j : ℝ)
    (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) :
    (∑ x, d x * (1+i*walsh a x) * (1+j*walsh b x)) =
      4 * ∑ x ∈ fibre m a b i j, d x := by
  classical
  unfold fibre
  rw [sum_filter, mul_sum]
  apply sum_congr rfl
  intro x _
  have ce (r : Bits m) : walsh r x = 1 ∨ walsh r x = -1 := (cube m).sign r x
  rcases ce a with ha | ha <;> rcases ce b with hb | hb <;>
    rcases hi with hi | hi <;> rcases hj with hj | hj <;>
    norm_num [ha, hb, hi, hj] <;> ring

/-- The scale-free sharp bound for arbitrary signed masses. -/
theorem affine_bound_pos (d : Bits m → ℝ) (D : ℝ) (hD : 0 < D)
    (h : ∀ (a b : Bits m) (i j : ℝ), (i = 1 ∨ i = -1) → (j = 1 ∨ j = -1) →
      |∑ x ∈ fibre m a b i j, d x| ≤ D) :
    (∑ x, |d x|)^2 ≤ 2 * (Fintype.card (Bits m) : ℝ) * D^2 := by
  let e := fun x => d x / (2*D)
  have ht : 0 < 2*D := by positivity
  have good : Passes (cube m) e := by
    intro a b i j hi hj
    change |∑ x, e x * (1 + i * walsh a x) * (1 + j * walsh b x)| ≤ 2
    rw [four_cells e a b i j hi hj]
    unfold e
    rw [← sum_div, abs_mul, abs_of_pos (by linarith : (0:ℝ)<4), abs_div,
      abs_of_pos ht, ← mul_div_assoc, div_le_iff₀ ht]
    linarith [h a b i j hi hj]
  have c := cube_bound e good
  unfold e at c
  simp_rw [abs_div, abs_of_pos ht, ← sum_div] at c
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos ht 2)] at c
  nlinarith only [c]

/-- The bound includes the degenerate case of vanishing fibre masses. -/
theorem affine_bound (d : Bits m → ℝ) (D : ℝ)
    (h : ∀ (a b : Bits m) (i j : ℝ), (i = 1 ∨ i = -1) → (j = 1 ∨ j = -1) →
      |∑ x ∈ fibre m a b i j, d x| ≤ D) :
    (∑ x, |d x|)^2 ≤ 2 * (Fintype.card (Bits m) : ℝ) * D^2 := by
  rcases lt_or_ge 0 D with hd | hd
  · exact affine_bound_pos d D hd h
  let L := ∑ x, |d x|
  have ln : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  rcases ln.eq_or_lt with he | hl
  · rw [← show (0 : ℝ) = ∑ x, |d x| from he, zero_pow (by decide : 2 ≠ 0)]
    positivity
  let N := (Fintype.card (Bits m) : ℝ)
  have n1 : 1 ≤ N := by
    unfold N
    exact_mod_cast Fintype.card_pos (α := Bits m)
  have n0 : 0 < N := by linarith
  let t := L / (2 * N)
  have tp : 0 < t := div_pos hl (by positivity)
  have c : L^2 ≤ 2*N*t^2 := affine_bound_pos d t tp fun a b i j hi hj =>
    (h a b i j hi hj).trans (hd.trans tp.le)
  have ke : L = 2*N*t := (mul_div_cancel₀ L (by positivity : 2*N ≠ 0)).symm
  have tl : t < L := by
    rw [ke]
    nlinarith only [tp, mul_le_mul_of_nonneg_right n1 tp.le]
  have ab : 2*N*t^2 = L*t := by rw [ke]; ring
  rw [ab, sq] at c
  exact False.elim ((not_lt_of_ge c) (mul_lt_mul_of_pos_left tl hl))

end TwoEquations
