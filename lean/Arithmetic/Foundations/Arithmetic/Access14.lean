import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max

/-!
# Lower bounds for existential definitions
Finite order, a tester with an arbitrary predicate, a diagonal perturbation
over a separated module and the dimension estimate for translates.
-/

namespace Access14

section FiniteOrder

variable {G : Type*} [Group G]

theorem commute_powers {u v z : G} (h : u * v = z * v * u)
    (hc : Commute u z) (n : ℕ) :
    u ^ n * v = z ^ n * v * u ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' u, mul_assoc, ih, ← mul_assoc, ← mul_assoc,
      (hc.pow_right n).eq, mul_assoc, mul_assoc, ← mul_assoc u v, h]
    simp only [pow_succ, mul_assoc, ← pow_succ' u]

theorem order_coprime [Finite G] {u v t z : G} {l : ℕ}
    (ht : t * u = u ^ l * t) (h : u * v = z * v * u)
    (hc : Commute u z) : Nat.Coprime (orderOf z) l := by
  have he : orderOf u = orderOf (u ^ l) := SemiconjBy.orderOf_eq t ht
  rw [orderOf_pow] at he
  have hu : Nat.Coprime (orderOf u) l :=
    (Nat.div_eq_self.mp he.symm).resolve_left (orderOf_pos u).ne'
  have hz : z ^ orderOf u = 1 := by
    have hv := commute_powers h hc (orderOf u)
    rw [pow_orderOf_eq_one, one_mul, mul_one] at hv
    exact mul_right_cancel (hv.symm.trans (one_mul v).symm)
  exact Nat.Coprime.of_dvd_left (orderOf_dvd_of_pow_eq_one hz) hu

end FiniteOrder

section Tester
open Module

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Any predicate of a list of readings which certifies a whole list of
zeros must see their span. No linearity of the predicate is assumed. -/
theorem forced_span (tests : I → V) (requested : J → V)
    (accept : (I → K) → Prop) (yes : accept 0)
    (sound : ∀ ell : Dual K V, accept (ell ∘ tests) → ∀ j, ell (requested j) = 0)
    (j : J) : requested j ∈ Submodule.span K (Set.range tests) := by
  let W := Submodule.span K (Set.range tests)
  have h : requested j ∈ W.dualAnnihilator.dualCoannihilator := by
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro φ hφ
    have zero : φ ∘ tests = 0 := by
      funext i
      exact (Submodule.mem_dualAnnihilator φ).mp hφ _
        (Submodule.subset_span (Set.mem_range_self i))
    apply sound φ _ j
    rw [zero]
    exact yes
  simpa only [Subspace.dualAnnihilator_dualCoannihilator_eq] using h

/-- If the left translates remain independent after passing to the test
module, the right translates must be numerous enough to span them. -/
theorem translate_bound [FiniteDimensional K V] [Fintype I] [Fintype J] {r d : ℕ}
    (L : Fin r × I → V) (B : Fin d × J → V)
    (hi : LinearIndependent K L)
    (hs : ∀ i, L i ∈ Submodule.span K (Set.range B)) :
    r * Fintype.card I ≤ d * Fintype.card J := by
  classical
  have hle : Submodule.span K (Set.range L) ≤ Submodule.span K (Set.range B) :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hs i)
  have h := (linearIndependent_iff_card_le_finrank_span.mp hi).trans
    ((Submodule.finrank_mono hle).trans (finrank_range_le_card (R := K) B))
  simpa using h

end Tester

section Pole
variable {A V I : Type*} [CommRing A] [AddCommGroup V] [Module A V]

/-- Clearing one pole. The hypotheses are a Bezout equality for the
diagonal entry and denominator, and the strict divisibility at q. -/
theorem one_layer {c D g q a b w : A} {x y : V}
    (bez : a*c + b*D = g) (div : D = g*q*w)
    (inj : Function.Injective (fun v : V => g • v))
    (eq : c • x = D • y) :
    ∃ z : V, x = q • z := by
  refine ⟨w • (a • y + b • x), inj ?_⟩
  change g • x = g • q • w • (a • y + b • x)
  calc
    g • x = a • (c • x) + b • (D • x) := by rw [← bez, add_smul, mul_smul, mul_smul]
    _ = D • (a • y + b • x) := by rw [eq, smul_comm a D, smul_comm b D, smul_add]
    _ = _ := by rw [div, mul_smul, mul_smul]

/-- The diagonal minus an arbitrary multiple of D has trivial kernel.
The linear map T need not act entrywise. Separation is only required for
V, so the index type of the diagonal can even be infinite. -/
theorem no_relation (T : (I → V) →ₗ[A] (I → V)) (c : I → A) (D q : A)
    (inj : Function.Injective (fun v : V => q • v))
    (sep : ∀ x : V, (∀ n : ℕ, ∃ v : V, x = (q ^ n) • v) → x = 0)
    (pole : ∀ i, ∀ x y : V, c i • x = D • y → ∃ z : V, x = q • z)
    (f : I → V) (hf : ∀ i, c i • f i = D • T f i) : f = 0 := by
  have aux (n : ℕ) (g : I → V) (hg : ∀ i, c i • g i = D • T g i) :
      ∀ i, ∃ v : V, g i = (q ^ n) • v := by
    induction n generalizing g with
    | zero => exact fun i => ⟨g i, by simp⟩
    | succ n ih =>
      choose h hh using fun i => pole i _ _ (hg i)
      have gh : g = q • h := funext hh
      have he (i : I) : c i • h i = D • T h i := by
        apply inj
        have e := hg i
        rw [gh, map_smul, Pi.smul_apply, Pi.smul_apply, smul_comm (c i) q,
            smul_comm D q] at e
        exact e
      intro i
      obtain ⟨v,hv⟩ := ih h he i
      exact ⟨v, by rw [hh i, hv, pow_succ', mul_smul]⟩
  exact funext fun i => sep (f i) (fun n => aux n f hf i)

end Pole
section Menu
open Finset
open scoped Classical
noncomputable section
variable {I Q : Type*} [Fintype I]

/-- A positive value lost at every strict enlargement of the library. -/
def essential (f : Finset I → ℕ) : Finset (Finset I) :=
  univ.filter fun T => 0 < f T ∧ ∀ U, T < U → f U < f T

/-- T q consists of names that leave a pole q present. -/
def residual (A : Finset Q) (T : Q → Finset I) (w : Q → ℕ) (S : Finset I) : ℕ :=
  (A.filter fun q => S ⊆ T q).sup w

theorem maximal_level {f : Finset I → ℕ} (hf : Antitone f)
    (S : Finset I) (hs : 0 < f S) :
    ∃ T ∈ essential f, S ⊆ T ∧ f T = f S := by
  let A := univ.filter fun T => S ⊆ T ∧ f T = f S
  have h : S ∈ A := by simp [A]
  obtain ⟨T,hT,ht⟩ := exists_max_image A card ⟨S,h⟩
  obtain ⟨hst,he⟩ := (mem_filter.mp hT).2
  refine ⟨T,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hs,?_⟩,hst,he⟩
  intro U hu
  apply lt_of_le_of_ne (hf hu.le)
  intro h'
  have hu' : U ∈ A :=
    mem_filter.mpr ⟨mem_univ _,hst.trans hu.le,h'.trans he⟩
  exact (card_lt_card hu).not_ge (ht U hu')

theorem exact_envelope {f : Finset I → ℕ} (hf : Antitone f) :
    residual (essential f) id f = f := by
  funext S
  apply le_antisymm
  · exact Finset.sup_le fun _ h => hf (mem_filter.mp h).2
  · by_cases h : 0 < f S
    · obtain ⟨T,hT,hsub,he⟩ := maximal_level hf S h
      exact he ▸ (show f T ≤ residual (essential f) id f S from
        le_sup (mem_filter.mpr ⟨hT,hsub⟩))
    · exact (Nat.eq_zero_of_not_pos h).le.trans (Nat.zero_le _)

/-- Distinct essential sets require distinct prime factors in any such
realization, even if the assigned heights are arbitrary. -/
theorem least_factors {f : Finset I → ℕ} (A : Finset Q) (T : Q → Finset I)
    (w : Q → ℕ) (repr : residual A T w = f) :
    (essential f).card ≤ A.card := by
  suffices essential f ⊆ A.image T from (card_le_card this).trans card_image_le
  intro S hs
  obtain ⟨hp,hd⟩ := (mem_filter.mp hs).2
  let B := A.filter fun j => S ⊆ T j
  have hb : B.Nonempty := by
    by_contra hn
    have he : B = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hzero : f S = 0 := by
      rw [← repr]
      change B.sup w = 0
      rw [he, sup_empty]
      rfl
    exact hp.ne' hzero
  obtain ⟨j,hj,hj'⟩ := exists_mem_eq_sup B hb w
  obtain ⟨hja,hst⟩ := mem_filter.mp hj
  refine mem_image.mpr ⟨j, hja, ?_⟩
  have hle : f S ≤ f (T j) := by
    rw [← repr]
    change B.sup w ≤ _
    rw [hj']
    exact le_sup (mem_filter.mpr ⟨hja,Subset.rfl⟩)
  exact (eq_of_le_of_not_lt hst fun h => (hd _ h).not_ge hle).symm

end
end Menu


end Access14
