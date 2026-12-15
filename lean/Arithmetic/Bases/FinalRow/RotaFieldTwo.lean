import Arithmetic.Bases.FinalRow.RotaFieldExclude

/-!
# The characteristic-two reduction

For two columns x and x' of one frame, their coordinatewise quotient
cannot have four equal entries, by orthogonality. For every full column
y in the opposite frame, the two four-element levels for y/x and y/x'
intersect in at least three positions. Each intersection is therefore the
same three-element level of x'/x, which makes the other frame singular.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5.Two

variable {K : Type*} [Field K] {X Y : Frame K}

def quotient (X : Frame K) (a c : Idx) : Vec K := fun i ↦ X.x c i / X.x a i

theorem quotient_small (h2 : (2 : K) = 0) {a c : Idx} (ha : Solid (X.x a))
    (hc : Solid (X.x c)) (hac : a ≠ c) (hs : Same (X.profile a)) (p : K) :
    #(level (quotient X a c) p) ≤ 3 := by
  by_contra! h
  obtain ⟨i, hi⟩ := Four.off (show Four (quotient X a c) p from h)
  have he (j : Idx) : quotient X a c j = X.u a j * X.x c j := by
    have hx := ha j
    have hh := hs j
    rw [Frame.profile] at hh
    rw [quotient, div_eq_iff hx]
    linear_combination -X.x c j * hh
  have hz : total (quotient X a c) = 0 := by
    simp_rw [total, he]
    exact X.dot_other hac
  rw [total_off h2 hi] at hz
  exact div_ne_zero (hc i) (ha i) hz

theorem quotient_large (h2 : (2 : K) = 0) (ht : Twisted X Y) {a c : Idx}
    (ha : Solid (X.x a)) (hc : Solid (X.x c)) (hs : Same (X.profile a))
    (hs' : Same (X.profile c)) {b : Idx} (hb : Solid (Y.x b)) :
    ∃ p, Major (quotient X a c) p ∧ ∃ I : Finset Idx, 3 ≤ #I ∧ I ⊆ level (quotient X a c) p ∧
      ∃ d : K, ∀ i ∈ I, Y.x b i = d * X.x a i := by
  obtain ⟨u, hu⟩ := ratio_four h2 ht ha hs b
  obtain ⟨v, hv⟩ := ratio_four h2 ht hc hs' b
  let I := level (ratio X Y a b) u ∩ level (ratio X Y c b) v
  have hI : 3 ≤ #I := by
    have hle : #(level (ratio X Y a b) u) + #(level (ratio X Y c b) v) ≤ #I + 5 :=
      overlap_bound _ _
    unfold Four at hu hv
    omega
  obtain ⟨r, hr⟩ := ratio_scale h2 ht ha (b := b) (I := I) (p := u)
    (fun _ hi ↦ mem_level.mp (mem_inter.mp hi).1)
  obtain ⟨s, hs''⟩ := ratio_scale h2 ht hc (b := b) (I := I) (p := v)
    (fun _ hi ↦ mem_level.mp (mem_inter.mp hi).2)
  obtain ⟨j, hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hI)
  have hn := left_ne_zero_of_mul ((hs'' j hj).symm.trans_ne (hb j))
  have hsub : I ⊆ level (quotient X a c) (r / s) := by
    intro i hi
    rw [mem_level, quotient, div_eq_div_iff (ha i) hn]
    linear_combination hr i hi - hs'' i hi
  exact ⟨r / s, hI.trans (card_le_card hsub), I, hI, hsub, r, hr⟩

theorem constant_impossible (h2 : (2 : K) = 0) (ht : Twisted X Y)
    (hx : X.Dense) (hy : Y.Dense) : False := by
  have hs (a : Idx) := profile_same h2 ht (hx a) ⟨0, hy 0⟩
  have hq (b : Idx) :=
    quotient_large h2 ht (hx 0) (hx 1) (hs 0) (hs 1) (hy b)
  obtain ⟨p, hp, _⟩ := hq 0
  let J := level (quotient X 0 1) p
  have hj : #J = 3 := le_antisymm
    (quotient_small h2 (hx 0) (hx 1) (by decide) (hs 0) p) hp
  have hd : #J + #(univ : Finset Idx) ≤ 6 := by
    apply Y.dim_one _ _ (X.x 0)
    intro b _
    obtain ⟨q, hq', I, hi, hs', d, hd⟩ := hq b
    have he := hp.unique hq'
    subst q
    have hI : I = J := eq_of_subset_of_card_le hs' (hj.le.trans hi)
    exact ⟨d, hI ▸ hd⟩
  rw [hj, card5] at hd
  omega

theorem reduce_twisted (h2 : (2 : K) = 0) (ht : Twisted X Y) : Reduced X Y := by
  by_cases hx : X.Coordinate
  · exact Or.inl ⟨hx, dense_of_coordinate h2 ht hx⟩
  by_cases hy : Y.Coordinate
  · exact Or.inr ⟨hy, dense_of_coordinate h2 ht.swap hy⟩
  obtain ⟨a, ha⟩ := full_exists h2 ht hx
  obtain ⟨b, hb⟩ := full_exists h2 ht.swap hy
  have hx' := dense_of_nonzero_profile h2 ht ha
    (fun i ↦ (profile_same h2 ht ha ⟨b, hb⟩ i).trans_ne one_ne_zero)
  have hy' := dense_of_nonzero_profile h2 ht.swap hb
    (fun i ↦ (profile_same h2 ht.swap hb ⟨a, ha⟩ i).trans_ne one_ne_zero)
  exact (constant_impossible h2 ht hx' hy').elim

end Rota.Field5.Two
