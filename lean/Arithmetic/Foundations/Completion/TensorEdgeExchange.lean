import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Edge exchange and the incidence lattice

This file proves the integral propagation step of *The last deficient slice in tensor
completion* in all orders. For order three it proves the whole argument after the
replacement lemma, including the passage from observed permutations to centrality.

No choice of coordinates for a vector is needed. Even permutations of the input space
work as changes of variables if the form separates different first inputs. For a concise
trilinear form this separation follows by subtracting the two inputs.
-/

namespace TensorEdgeExchange

open Finset

variable {ι V W : Type*}

section Lattice

variable [DecidableEq ι]

/-- The ordinary integral incidence vector of an edge. -/
def incidence (s : Finset ι) (i : ι) : ℤ := if i ∈ s then 1 else 0

/-- The observed rows generate a lattice in the free group of labels. -/
def lattice (H : Set (Finset ι)) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ (incidence '' H)

variable [Fintype ι] {G : Type*} [CommGroup G]

theorem sum_incidence (s : Finset ι) : ∑ i, incidence s i = (s.card : ℤ) := by
  unfold incidence
  rw [Finset.sum_ite_mem univ s (fun _ ↦ (1 : ℤ)), univ_inter]
  simp

theorem product_incidence (T : ι → G) (s : Finset ι) :
    ∏ i, T i ^ incidence s i = ∏ i ∈ s, T i := by
  have he (i : ι) : T i ^ incidence s i = if i ∈ s then T i else 1 := by
    by_cases hi : i ∈ s <;> simp [incidence, hi]
  simp_rw [he]
  rw [Finset.prod_ite_mem, univ_inter]

/-- No division in the group is needed. A lattice representation of a new k-set
uses a total coefficient of one because all the generators have size k. -/
theorem product_on_lattice {H : Set (Finset ι)} {k : ℕ} (hk : 0 < k)
    (uniform : ∀ s ∈ H, s.card = k) (T : ι → G) (p : G)
    (obs : ∀ s ∈ H, ∏ i ∈ s, T i = p) {e : Finset ι} (he : e.card = k)
    (hspan : incidence e ∈ lattice H) : ∏ i ∈ e, T i = p := by
  have aux (z : ι → ℤ) (hz : z ∈ lattice H) :
      ∃ m : ℤ, (∑ i, z i) = m * k ∧ (∏ i, T i ^ z i) = p ^ m := by
    unfold lattice at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s, hs, rfl⟩ := hz
      exact ⟨1, by rw [sum_incidence, uniform s hs, one_mul],
        by rw [product_incidence, obs s hs, zpow_one]⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add z w _ _ iz iw =>
      obtain ⟨m, hm, hp⟩ := iz
      obtain ⟨n, hn, hq⟩ := iw
      refine ⟨m+n, ?_, ?_⟩
      · simp only [Pi.add_apply, Finset.sum_add_distrib, hm, hn, add_mul]
      · simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, hp, hq]
    | smul a z _ iz =>
      obtain ⟨m, hm, hp⟩ := iz
      refine ⟨m*a, ?_, ?_⟩
      · simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, ← Finset.mul_sum, hm]
        ring
      · have heq (i : ι) : (a • z) i = z i * a := by
          simp [mul_comm]
        simp_rw [heq, zpow_mul]
        rw [Finset.prod_zpow, hp]
  obtain ⟨m, hm, hp⟩ := aux _ hspan
  rw [sum_incidence, he] at hm
  have hk' : (k : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hk.ne'
  have hm1 : m = 1 := mul_right_cancel₀ hk' (hm.symm.trans (one_mul _).symm)
  rwa [product_incidence, hm1, zpow_one] at hp

end Lattice

section Centre

variable {f : V → V → V → W}

def Separates (f : V → V → V → W) : Prop :=
  ∀ x x', (∀ y z, f x y z = f x' y z) → x = x'

/-- The operator may pass from the first slot to either of the two others. -/
def Central (f : V → V → V → W) (A : Equiv.Perm V) : Prop :=
  ∀ x y z, f (A x) y z = f x (A y) z ∧ f (A x) y z = f x y (A z)

/-- The third slot lets one interchange the order of two operators. -/
theorem central_commute (sep : Separates f) {A B : Equiv.Perm V}
    (hA : Central f A) (hB : Central f B) : A * B = B * A := by
  ext x
  refine sep _ _ fun y z ↦ ?_
  calc
    f (A (B x)) y z = f (B x) (A y) z := (hA _ _ _).1
    _ = f x (A y) (B z) := (hB _ _ _).2
    _ = f (A x) y (B z) := (hA _ _ _).1.symm
    _ = f (B (A x)) y z := (hB _ _ _).2.symm

/-- The invertible changes of coordinates that can be moved between slots. -/
def centre (f : V → V → V → W) (sep : Separates f) : Subgroup (Equiv.Perm V) where
  carrier := {A | Central f A}
  one_mem' := by intro x y z; exact ⟨rfl, rfl⟩
  mul_mem' := by
    intro A B hA hB x y z
    have he := central_commute sep hA hB
    constructor
    · calc
        f (A (B x)) y z = f (B x) (A y) z := (hA _ _ _).1
        _ = f x ((B * A) y) z := (hB _ _ _).1
        _ = _ := by rw [← he]
    · calc
        f (A (B x)) y z = f (B x) y (A z) := (hA _ _ _).2
        _ = f x y ((B * A) z) := (hB _ _ _).2
        _ = _ := by rw [← he]
  inv_mem' := by
    intro A hA x y z
    constructor
    · simpa only [Equiv.Perm.apply_inv_self] using (hA (A⁻¹ x) (A⁻¹ y) z).1.symm
    · simpa only [Equiv.Perm.apply_inv_self] using (hA (A⁻¹ x) y (A⁻¹ z)).2.symm

instance centreCommGroup (sep : Separates f) : CommGroup (centre f sep) where
  __ := inferInstanceAs (Group (centre f sep))
  mul_comm A B := Subtype.ext (central_commute sep A.property B.property)

end Centre

section Triples

variable [DecidableEq ι]
variable {f g : V → V → V → W} {H : Set (Finset ι)} {T : ι → Equiv.Perm V}

/-- The replacement lemma writes the competitor on an ordered triple as g applied
to three transformed inputs. The observations prescribe the original form f. -/
def Observed (H : Set (Finset ι)) (T : ι → Equiv.Perm V) (f g : V → V → V → W) : Prop :=
  ∀ i j k, {i,j,k} ∈ H → ∀ x y z, g (T i x) (T j y) (T k z) = f x y z

/-- Read an observed triple in two orders to move the relative operator between slots. -/
theorem central_at_edge (obs : Observed H T f g) {i j k : ι} (he : {i,j,k} ∈ H) :
    Central f ((T i)⁻¹ * T j) := by
  have hji : {j,i,k} ∈ H := by rw [Finset.insert_comm]; exact he
  have hik : {i,k,j} ∈ H := by rw [Finset.pair_comm k j]; exact he
  have hjk : {j,k,i} ∈ H := by rw [Finset.pair_comm k i]; exact hji
  intro x y z
  constructor
  · rw [← obs i j k he, ← obs j i k hji]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.apply_inv_self]
  · rw [← obs i k j hik, ← obs j k i hjk]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.apply_inv_self]

/-- The graph obtained by joining labels occurring in a common observation. -/
def together (H : Set (Finset ι)) (i j : ι) : Prop := ∃ k, {i,j,k} ∈ H

theorem central_along_walk (sep : Separates f) (obs : Observed H T f g) {b : ι}
    (hb : T b = 1) {i : ι} (hr : Relation.ReflTransGen (together H) b i) :
    T i ∈ centre f sep := by
  induction hr with
  | refl => rw [hb]; exact (centre f sep).one_mem
  | @tail i j _ h ih =>
    obtain ⟨k,hk⟩ := h
    have hh : (T i)⁻¹ * T j ∈ centre f sep := central_at_edge obs hk
    have prod := (centre f sep).mul_mem ih hh
    rwa [mul_inv_cancel_left] at prod

/-- All three operators may be collected in the first slot. -/
theorem collect (sep : Separates f) (A B C : centre f sep) (x y z : V) :
    f (A.val x) (B.val y) (C.val z) = f ((A * (B * C)).val x) y z := by
  have hB : Central f B.val := B.property
  have hC : Central f C.val := C.property
  calc
    _ = f (B.val (A.val x)) y (C.val z) := (hB _ _ _).1.symm
    _ = f ((C * (B * A)).val x) y z := (hC _ _ _).2.symm
    _ = _ := by rw [show C * (B * A) = A * (B * C) by ac_rfl]

theorem product_triple {G : Type*} [CommGroup G] (U : ι → G) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∏ v ∈ ({i,j,k} : Finset ι), U v = U i * (U j * U k) := by
  rw [Finset.prod_insert (by simp [hij,hik]), Finset.prod_insert (by simp [hjk])]
  exact congrArg (fun r ↦ U i * (U j * r)) (prod_singleton U k)

variable [Fintype ι]

/-- For order three, the integral span forces the form on every target triple.
The hypotheses are precisely the data used after the replacement lemma: the changes
of variables have been normalised to the identity at one label b. -/
theorem force_triple (sep : Separates f) (obs : Observed H T f g)
    (uniform : ∀ e ∈ H, e.card = 3) {b : ι} (hb : T b = 1)
    (connected : ∀ i, Relation.ReflTransGen (together H) b i)
    (nonempty : H.Nonempty)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hspan : incidence {i,j,k} ∈ lattice H) (x y z : V) :
    g (T i x) (T j y) (T k z) = f x y z := by
  let U : ι → centre f sep :=
    fun v ↦ ⟨T v, central_along_walk sep obs hb (connected v)⟩
  obtain ⟨s, hs⟩ := nonempty
  obtain ⟨a, c, d, _, _, _, rfl⟩ := Finset.card_eq_three.mp (uniform s hs)
  let P := U a * (U c * U d)
  -- Solve once for the unknown form g on any observed edge.
  have hg (u v w : V) : g u v w = f ((P⁻¹).val u) v w := by
    have he := obs a c d hs ((T a)⁻¹ u) ((T c)⁻¹ v) ((T d)⁻¹ w)
    simp only [Equiv.Perm.apply_inv_self] at he
    rw [he]
    have hinv : P⁻¹ = (U a)⁻¹ * ((U c)⁻¹ * (U d)⁻¹) := by
      simp only [P, mul_inv]
    rw [hinv]
    exact collect sep (U a)⁻¹ (U c)⁻¹ (U d)⁻¹ u v w
  have value (a c d : ι) (u v w : V) :
      g (T a u) (T c v) (T d w) =
        f ((P⁻¹ * (U a * (U c * U d))).val u) v w := by
    rw [hg, ← mul_assoc]
    exact collect sep (P⁻¹ * U a) (U c) (U d) u v w
  have calibrated : ∀ s ∈ H, ∏ v ∈ s, U v = P := by
    intro e he
    obtain ⟨a,c,d,hac,had,hcd,rfl⟩ := Finset.card_eq_three.mp (uniform e he)
    rw [product_triple U hac had hcd]
    have hunit : P⁻¹ * (U a * (U c * U d)) = 1 := by
      apply Subtype.ext
      ext u
      refine sep _ _ fun v w ↦ ?_
      exact (value a c d u v w).symm.trans (obs a c d he u v w)
    exact (inv_mul_eq_one.mp hunit).symm
  have hcard : ({i,j,k} : Finset ι).card = 3 :=
    Finset.card_eq_three.mpr ⟨i,j,k,hij,hik,hjk,rfl⟩
  have hprod := product_on_lattice (by decide : 0 < 3) uniform U P calibrated hcard hspan
  rw [product_triple U hij hik hjk] at hprod
  rw [value, hprod, inv_mul_cancel]
  rfl

end Triples

end TensorEdgeExchange
