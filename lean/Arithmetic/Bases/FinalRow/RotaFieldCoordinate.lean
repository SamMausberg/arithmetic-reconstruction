import Arithmetic.Bases.FinalRow.RotaFieldCTest

/-!
# A universal coordinate prefix at rank five

Choose any independent pair in the projection onto the last two
coordinates. Each other column can replace at least one member of this
pair. If every design failed, the triangle equations for the two choices
of pair would force the incoming and outgoing columns to agree projectively
on the first three coordinates. Thus those three rows would span a space
of dimension at most two.
-/
open Matrix Function
open scoped Classical
noncomputable section
namespace Rota.Field5

variable {K : Type*} [Field K] {X : Mat K} {p q r : Idx}

namespace Coordinate

lemma relation (hx : X.det ≠ 0) (i j k l : Idx) (a b c : K)
    (h : ∀ m, a * X i m + b * X j m + c * X k m = 0) :
    a * (1 : Mat K) i l + b * (1 : Mat K) j l + c * (1 : Mat K) k l = 0 := by
  rw [← X.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hx)]
  simp only [Matrix.mul_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun m _ ↦ by
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← add_mul,← add_mul,h,zero_mul])

lemma bottom_exists (hx : X.det ≠ 0) (hf : Full X) :
    ∃ p q, bottom X p q ≠ 0 := by
  by_contra! h
  have he := relation hx 3 4 0 3 (X 4 0) (-X 3 0) 0 (fun m ↦ by
    specialize h m 0
    unfold bottom at h
    rw [zero_mul,add_zero,← h]
    ring)
  exact hf 4 0 (by simpa [Matrix.one_apply] using he)

lemma bottom_symm (hb : bottom X p q ≠ 0) : bottom X q p ≠ 0 := by
  have hh : bottom X q p = -bottom X p q := by unfold bottom; ring
  rw [hh]; exact neg_ne_zero.mpr hb

lemma bottom_replace (hf : Full X) (r : Idx) (hb : bottom X p q ≠ 0) :
    bottom X p r ≠ 0 ∨ bottom X q r ≠ 0 := by
  by_contra! h
  have hh : bottom X p q * X 4 r =
      bottom X p r * X 4 q - bottom X q r * X 4 p := by unfold bottom; ring
  rw [h.1,h.2,zero_mul,zero_mul,sub_zero] at hh
  exact mul_ne_zero hb (hf 4 r) hh

lemma Same.refl (X : Mat K) (i : Idx) : Same X i i :=
  ⟨mul_comm _ _,mul_comm _ _⟩

lemma Same.propagate (hf : Full X) (hs : Same X r p) {a b c : K}
    (hp : a * X 0 p + b * X 1 p + c * X 2 p = 0) :
    a * X 0 r + b * X 1 r + c * X 2 r = 0 := by
  apply mul_right_cancel₀ (hf 1 p)
  calc
    _ = a * (X 0 r * X 1 p) + b * (X 1 r * X 1 p) + c * (X 2 r * X 1 p) := by ring
    _ = (a * X 0 p + b * X 1 p + c * X 2 p) * X 1 r := by rw [hs.1,hs.2]; ring
    _ = _ := by rw [hp,zero_mul,zero_mul]

lemma covered (hf : Full X) (h : ¬ Prefix 1 1 1 X) (hb : bottom X p q ≠ 0)
    (r : Idx) : Same X r p ∨ Same X r q := by
  by_cases hpr : p = r
  · subst r; exact Or.inl (Same.refl _ _)
  by_cases hqr : q = r
  · subst r; exact Or.inr (Same.refl _ _)
  have hpq : p ≠ q := by
    rintro rfl
    exact hb (by unfold bottom; ring)
  rcases bottom_replace hf r hb with h' | h'
  · exact Or.inr (same_of_switch hf h hb h' hpq hpr hqr)
  exact Or.inl (same_of_switch hf h (bottom_symm hb) h' hpq.symm hqr hpr)

lemma no_cover (hx : X.det ≠ 0) (hf : Full X) (h : ∀ r, Same X r p ∨ Same X r q) :
    False := by
  have rel (a b c : K) (hp : a * X 0 p + b * X 1 p + c * X 2 p = 0)
      (hq : a * X 0 q + b * X 1 q + c * X 2 q = 0) (l : Idx) :=
    relation hx 0 1 2 l a b c (fun m ↦ (h m).elim
      (fun hh ↦ hh.propagate hf hp) (fun hh ↦ hh.propagate hf hq))
  let c := X 0 p * X 1 q - X 1 p * X 0 q
  have hc : c = 0 := by
    have he := rel (X 1 p * X 2 q - X 2 p * X 1 q)
      (X 2 p * X 0 q - X 0 p * X 2 q) c (by unfold c; ring) (by unfold c; ring) 2
    simpa [Matrix.one_apply] using he
  have he := rel (X 1 p) (-X 0 p) 0 (by ring) (by
    unfold c at hc
    have hh := sub_eq_zero.mp hc
    rw [neg_mul,← hh]
    ring) 0
  exact hf 1 p (by simpa [Matrix.one_apply] using he)

end Coordinate

/-- Three coordinate rows and any full-support basis supply a single
    four-row prefix whose five hyperplane forms are independent. -/
theorem coordinate_prefix (hx : X.det ≠ 0) (hf : Full X) : Prefix 1 1 1 X := by
  obtain ⟨p,q,hb⟩ := Coordinate.bottom_exists hx hf
  by_contra h
  exact Coordinate.no_cover hx hf (Coordinate.covered hf h hb)

end Rota.Field5
