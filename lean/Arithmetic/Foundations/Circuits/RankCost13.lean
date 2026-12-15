import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max

/-!
# Support cost of matching Boolean moments

We identify a pattern with the set of coordinates where it equals one.
The moment indexed by `S` is the response to the squarefree monomial on `S`.
The proof uses no division and covers fields of characteristic two.
-/

namespace RankCost
open Finset
open scoped Classical
noncomputable section

variable {I k : Type*} [Fintype I] [Field k]

/-- Patterns with nonzero coefficient, after combining any repetitions. -/
def support (c : Finset I → k) : Finset (Finset I) :=
  univ.filter fun z => c z ≠ 0

@[simp] theorem mem_support {c : Finset I → k} {z : Finset I} :
    z ∈ support c ↔ c z ≠ 0 := by
  simp [support]

variable [DecidableEq I]

/-- The sum of the coefficients at patterns containing all of `S`. -/
def moment (c : Finset I → k) (S : Finset I) : k :=
  ∑ z with S ⊆ z, c z

/-- Total coefficient after fixing the coordinates in `A` to one and in `B` to zero. -/
def slice (c : Finset I → k) (A B : Finset I) : k :=
  ∑ z with A ⊆ z ∧ Disjoint B z, c z

theorem slice_split (c : Finset I → k) (A B : Finset I) (b : I) :
    slice c A (insert b B) + slice c (insert b A) B = slice c A B := by
  simp only [slice, sum_filter, ← sum_add_distrib, disjoint_insert_left, insert_subset_iff]
  apply sum_congr rfl
  intro z _
  by_cases h : b ∈ z <;> simp [h]

/-- When all moments of lower order vanish, each zero coordinate changes
the sign of the mass of a fully specified pattern on `A ∪ B`. -/
theorem slice_eq (c : Finset I → k) (A B : Finset I)
    (hd : Disjoint A B)
    (hv : ∀ T : Finset I, T.card < (A ∪ B).card → moment c T = 0) :
    slice c A B = (-1 : k) ^ B.card * moment c (A ∪ B) := by
  induction B using Finset.induction_on generalizing A with
  | empty => simp [slice, moment]
  | @insert b B hb ih =>
    obtain ⟨ha, hd'⟩ := disjoint_insert_right.mp hd
    have lt : (A ∪ B).card < (A ∪ insert b B).card := by
      rw [union_insert, card_insert_of_notMem (by simp [ha, hb])]
      exact Nat.lt_succ_self _
    have h0 : slice c A B = 0 := by
      rw [ih A hd' (fun T h => hv T (h.trans lt)), hv _ lt, mul_zero]
    have he := eq_neg_of_add_eq_zero_left ((slice_split c A B b).trans h0)
    have hv' : ∀ T : Finset I, T.card < (insert b A ∪ B).card → moment c T = 0 := by
      simpa only [insert_union, union_insert] using hv
    rw [he, ih _ (disjoint_insert_left.mpr ⟨hb, hd'⟩) hv',
      insert_union, union_insert, card_insert_of_notMem hb, pow_succ, mul_neg_one, neg_mul]

/-- A nonzero coefficient of maximal order is itself a nonzero moment.
Hence there is a first order at which the moments do not vanish. -/
theorem first_moment (c : Finset I → k) (hc : c ≠ 0) :
    ∃ S : Finset I, moment c S ≠ 0 ∧
      ∀ T : Finset I, T.card < S.card → moment c T = 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hc
  obtain ⟨z, hz, hmax⟩ := exists_max_image (support c) card ⟨x, mem_support.mpr hx⟩
  have eq : moment c z = c z := by
    unfold moment
    apply sum_eq_single_of_mem z (by simp)
    intro y hy hne
    by_contra h
    exact hne (eq_of_subset_of_card_le (mem_filter.mp hy).2
      (hmax y (mem_support.mpr h))).symm
  have hn : moment c z ≠ 0 := eq ▸ mem_support.mp hz
  obtain ⟨S, hS, hmin⟩ := exists_min_image (support (moment c)) card ⟨z, mem_support.mpr hn⟩
  refine ⟨S, mem_support.mp hS, ?_⟩
  intro T hT
  by_contra h
  exact hT.not_ge (hmin T (mem_support.mpr h))

/-- If `S` indexes a nonzero moment of minimum order, the support
realizes every binary pattern on `S`. -/
theorem full_projection (c : Finset I → k) (S : Finset I)
    (hn : moment c S ≠ 0)
    (hv : ∀ T : Finset I, T.card < S.card → moment c T = 0) :
    (support c).image (fun z => z ∩ S) = S.powerset := by
  apply Subset.antisymm
  · intro U hU
    obtain ⟨z, _, rfl⟩ := mem_image.mp hU
    exact mem_powerset.mpr inter_subset_right
  · intro U hU
    have sub := mem_powerset.mp hU
    have eq := union_sdiff_of_subset sub
    have nz : slice c U (S \ U) ≠ 0 := by
      rw [slice_eq c _ _ disjoint_sdiff (by rw [eq]; exact hv), eq]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hn
    obtain ⟨z, hz, hcz⟩ := exists_ne_zero_of_sum_ne_zero nz
    obtain ⟨su, disj⟩ := (mem_filter.mp hz).2
    refine mem_image.mpr ⟨z, mem_support.mpr hcz, ?_⟩
    calc
      z ∩ S = z ∩ (U ∪ S \ U) := congrArg (z ∩ ·) eq.symm
      _ = U := by
        rw [inter_union_distrib_left, inter_eq_right.mpr su,
          disjoint_iff_inter_eq_empty.mp disj.symm, union_empty]

/-- If every moment below order `r` vanishes, a nonzero array uses at
least `2 ^ r` distinct patterns. -/
theorem support_bound (c : Finset I → k) {r : ℕ} (hc : c ≠ 0)
    (hv : ∀ S : Finset I, S.card < r → moment c S = 0) :
    2 ^ r ≤ (support c).card := by
  obtain ⟨S, hn, hmin⟩ := first_moment c hc
  have hr : r ≤ S.card := le_of_not_gt fun h => hn (hv S h)
  calc
    2 ^ r ≤ 2 ^ S.card := Nat.pow_le_pow_right (by decide) hr
    _ = S.powerset.card := (card_powerset S).symm
    _ = ((support c).image (fun z => z ∩ S)).card := by rw [full_projection c S hn hmin]
    _ ≤ (support c).card := card_image_le

/-- Subtract the array from a unit mass at the all-ones pattern. -/
def residual (c : Finset I → k) (z : Finset I) : k :=
  (if z = univ then 1 else 0) - c z

theorem moment_residual (c : Finset I → k) (S : Finset I) :
    moment (residual c) S = 1 - moment c S := by
  unfold moment residual
  rw [sum_sub_distrib]
  simp

theorem support_residual (c : Finset I → k) (h : c univ = 0) :
    support (residual c) = insert univ (support c) := by
  ext z
  by_cases hz : z = univ <;> simp [residual, hz, h]

/-- If an array omits the all-ones pattern and matches its responses below
order `r`, it must use at least `2 ^ r - 1` other patterns. -/
theorem matching_bound (c : Finset I → k) {r : ℕ} (h : c univ = 0)
    (hv : ∀ S : Finset I, S.card < r → moment c S = 1) :
    2 ^ r - 1 ≤ (support c).card := by
  have hn : residual c ≠ 0 := by
    apply Function.ne_iff.mpr
    exact ⟨univ, by simp [residual, h]⟩
  have hh := support_bound (residual c) (r := r) hn fun S hs => by
    rw [moment_residual, hv S hs, sub_self]
  rw [support_residual c h, card_insert_of_notMem (by simp [h])] at hh
  exact Nat.sub_le_iff_le_add.mpr hh

/-- The same bound applies to a presentation by arbitrary weighted terms.
Repeated patterns and cancellations are permitted. -/
theorem term_bound {J : Type*} [Fintype J] (p : J → Finset I) (w : J → k)
    {r : ℕ} (h : ∀ j, p j ≠ univ)
    (hv : ∀ S : Finset I, S.card < r → (∑ j with S ⊆ p j, w j) = 1) :
    2 ^ r - 1 ≤ (univ.image p).card ∧ (univ.image p).card ≤ Fintype.card J := by
  let c := fun z : Finset I => ∑ j with p j = z, w j
  have absent : c univ = 0 := by simp [c, h]
  have agree (S : Finset I) (hs : S.card < r) : moment c S = 1 := by
    rw [← hv S hs]
    unfold moment c
    simp_rw [sum_filter (ι := J)]
    rw [sum_comm]
    simp
  have sub : support c ⊆ univ.image p := by
    intro z hz
    obtain ⟨j, hj, _⟩ := exists_ne_zero_of_sum_ne_zero (mem_support.mp hz)
    exact mem_image.mpr ⟨j, mem_univ _, (mem_filter.mp hj).2⟩
  exact ⟨(matching_bound c absent agree).trans (card_le_card sub),
    card_image_le.trans_eq card_univ⟩

/-- Signed mass on the face where the only coordinates allowed to vanish
are those in `S`. Its sign is determined by the number of zeros. -/
def face (S : Finset I) (z : Finset I) : k :=
  if zᶜ ⊆ S then (-1 : k) ^ zᶜ.card else 0

@[simp] theorem face_univ (S : Finset I) : face (k := k) S univ = 1 := by
  simp [face]

theorem card_support_face (S : Finset I) :
    (support (face (k := k) S)).card = 2 ^ S.card := by
  rw [← card_powerset]
  apply card_bijective (fun z : Finset I => zᶜ) (Function.Involutive.bijective compl_compl)
  intro z
  by_cases hz : zᶜ ⊆ S <;> simp [face, hz]

/-- Summing on a face cancels in pairs unless all free coordinates
are among the coordinates required to be one. -/
theorem moment_face (S T : Finset I) :
    moment (face (k := k) S) T = if S ⊆ T then 1 else 0 := by
  calc
    moment (face (k := k) S) T =
        ∑ A ∈ (S \ T).powerset, (-1 : k) ^ A.card := by
      unfold moment face
      rw [← sum_filter]
      apply sum_bijective (fun z : Finset I => zᶜ) (Function.Involutive.bijective compl_compl)
      · intro z
        simp only [mem_filter, mem_univ, true_and, mem_powerset, subset_sdiff,
          disjoint_compl_left_iff, le_iff_subset, and_comm]
      · exact fun _ _ => rfl
    _ = _ := by
      have h := congrArg (fun n : ℤ => (n : k))
        (sum_powerset_neg_one_pow_card (x := S \ T))
      simpa [Int.cast_sum, apply_ite, sdiff_eq_empty_iff_subset] using h

/-- Both bounds are attained for every feasible order, including `r = 0`. -/
theorem sharpness (I k : Type*) [Fintype I] [DecidableEq I] [Field k]
    {r : ℕ} (hr : r ≤ Fintype.card I) :
    (∃ d : Finset I → k, d ≠ 0 ∧ (support d).card = 2 ^ r ∧
      ∀ T : Finset I, T.card < r → moment d T = 0) ∧
    (∃ c : Finset I → k, c univ = 0 ∧ (support c).card = 2 ^ r - 1 ∧
      ∀ T : Finset I, T.card < r → moment c T = 1) := by
  obtain ⟨S, hS⟩ := (powersetCard_nonempty (s := (univ : Finset I))).mpr
    (by simpa using hr : r ≤ (univ : Finset I).card)
  have e := mem_powersetCard_univ.mp hS
  let d := face (k := k) S
  have top : d univ = 1 := face_univ S
  have count : (support d).card = 2 ^ r := (card_support_face S).trans (by rw [e])
  have low (T : Finset I) (ht : T.card < r) : moment d T = 0 := by
    rw [show d = face (k := k) S from rfl, moment_face, if_neg]
    exact fun h => ht.not_ge (e ▸ card_le_card h)
  constructor
  · exact ⟨d, Function.ne_iff.mpr ⟨univ, by simp [top]⟩, count, low⟩
  · refine ⟨residual d, by simp [residual, top], ?_, ?_⟩
    · have eq : support (residual d) = (support d).erase univ := by
        ext z
        by_cases hz : z = univ <;> simp [residual, hz, top]
      rw [eq, card_erase_of_mem (by simp [top]), count]
    · intro T ht
      rw [moment_residual, low T ht, sub_zero]

/-- Complete feasibility criterion for a bound on the number of patterns.
If `r` exceeds the number of coordinates, the test on all coordinates
already forces the forbidden top coefficient to be one. -/
theorem matching_iff (I k : Type*) [Fintype I] [DecidableEq I] [Field k] (r m : ℕ) :
    (∃ c : Finset I → k, c univ = 0 ∧ (support c).card ≤ m ∧
      ∀ T : Finset I, T.card < r → moment c T = 1) ↔
    r ≤ Fintype.card I ∧ 2 ^ r - 1 ≤ m := by
  constructor
  · rintro ⟨c, h, hc, hv⟩
    refine ⟨?_, (matching_bound c h hv).trans hc⟩
    by_contra! hr
    have test := hv univ (by simpa using hr)
    simp [moment, sum_filter, h] at test
  · rintro ⟨hr, hm⟩
    obtain ⟨c, h, hc, hv⟩ := (sharpness I k hr).2
    exact ⟨c, h, hc.trans_le hm, hv⟩


end
end RankCost
