import Arithmetic.Bases.Prefix.DeltaShift
import Mathlib.Logic.Equiv.Set

/-! Words of directions in the rank-two quotients. A common blocker
    determines every direction. Distinct blockers in a basis cannot
    have the same directions at all but one position. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {R : Rank α} {B X Y : Set α}
  {σ x y : α → α} {D : α → Set α} {i j a b u v : α}

/-- Extend any two prescribed assignments to a bijection. -/
lemma order_two (h : BijOn x B X) (hi : i ∈ B) (hj : j ∈ B) (hij : i ≠ j)
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    ∃ y, BijOn y B X ∧ y i = a ∧ y j = b := by
  classical
  let z := Equiv.swap (x i) a ∘ x
  have hz : BijOn z B X :=
    (Equiv.swap_bijOn_self (iff_of_true (h.mapsTo hi) ha)).comp h
  have zi : z i = a := Equiv.swap_apply_left _ _
  have hne : z i ≠ z j := fun he ↦ hij (hz.injOn hi hj he)
  refine ⟨Equiv.swap (z j) b ∘ z,
    (Equiv.swap_bijOn_self (iff_of_true (hz.mapsTo hj) hb)).comp hz,?_,Equiv.swap_apply_left _ _⟩
  rw [comp_apply,Equiv.swap_apply_of_ne_of_ne hne (zi ▸ hab),zi]

namespace Orbit
variable [Finite α] (O : Orbit R B σ)
include O

/-- In each rank-two quotient the blocker's direction is the prescribed
    one, since the blocker is not a loop. -/
lemma same_direction (hx : Matched R B X x) (hu : Blocker R B σ x u)
    (hl : u ∈ R.live) (hi : i ∈ B) :
    R.cl (half B σ i (x i)) = R.cl (half B σ i u) := by
  have hs : half B σ i u ⊆ R.cl (half B σ i (x i)) :=
    insert_subset_iff.mpr ⟨hu i hi,(subset_insert _ _).trans (R.subset_cl _)⟩
  refine (R.cl_eq_of_sub hs ?_).symm
  have hr := R.grow (O.active hx hu hl hi)
  have hr' := (O.half_rank hi (hx.2 i hi)).1
  have hc := O.cut_rank hi
  unfold half at *
  omega

lemma common_rank (hd : Directed R B σ D) (hi : i ∈ B)
    (ha : ∀ j ∈ B, j ≠ i → a ∈ R.cl (D j))
    (hb : ∀ j ∈ B, j ≠ i → b ∈ R.cl (D j)) : R {a,b} ≤ 1 := by
  have hh : ∀ j ∈ B \ {i}, {a,b} ⊆ R.cl (D j) := by
    rintro j ⟨hj,hji⟩
    exact pair_subset_iff.mpr ⟨ha j hj hji,hb j hj hji⟩
  have hr := R.witness_rank (O.proper hd (diff_singleton_ssubset.mpr hi)) hh
  have hc := ncard_diff_singleton_add_one hi
  rw [R.base_ncard O.base] at hc
  omega

/-- Agreements outside a single position force two obstructions from
    the same basis to be identical. -/
lemma blocker_eq (hY : R.Base Y) (hx : Matched R B X x) (hi : i ∈ B)
    (hu : u ∈ Y) (hv : v ∈ Y) (hux : Blocker R B σ x u) (hvy : Blocker R B σ y v)
    (h : ∀ j ∈ B, j ≠ i → R.cl (half B σ j (x j)) = R.cl (half B σ j (y j))) :
    u = v := by
  by_contra hne
  have hh := O.common_rank (O.directs hx) hi (a := u) (b := v)
    (fun j hj _ ↦ hux j hj) (fun j hj hji ↦ by rw [h j hj hji]; exact hvy j hj)
  rw [hY.two hu hv hne] at hh
  omega

/-- Two distinct labels of the full-support first row have different words. -/
lemma different (hX : R.Base X) (hf : Full R B X) (hi : i ∈ B)
    (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) :
    ∃ j ∈ B, R.cl (half B σ j a) ≠ R.cl (half B σ j b) := by
  by_contra! he
  have hd : Directed R B σ (fun k ↦ half B σ k a) := fun k hk ↦
    ⟨subset_insert _ _,(O.half_rank hk (hf k hk _ ha)).2⟩
  have hh := O.common_rank hd hi (a := a) (b := b)
    (fun k _ _ ↦ R.subset_cl _ (mem_insert _ _))
    (fun k hk _ ↦ by rw [he k hk]; exact R.subset_cl _ (mem_insert _ _))
  rw [hX.two ha hb hne] at hh
  omega

/-- If there were no completion, at every position distinct first-row
    labels would have to point in distinct directions. Compare assignments
    differing by one transposition at a coincidence and a discrepancy. -/
lemma separates [Nonempty α] (hX : R.Base X) (hY : R.Base Y)
    (hn : ¬ Finish R B σ X Y) (hi : i ∈ B) :
    InjOn (fun a ↦ R.cl (half B σ i a)) X := by
  classical
  have hf := O.full hX hY hn
  intro a ha b hb he
  by_contra hne
  obtain ⟨j,hj,hj'⟩ := O.different hX hf hi ha hb hne
  have hij : i ≠ j := by rintro rfl; exact hj' he
  obtain ⟨z,hz,_⟩ := R.match_support O.base hX
  obtain ⟨x,hx,hxi,hxj⟩ := order_two hz hi hj hij ha hb hne
  let y := x ∘ Equiv.swap i j
  have hy : BijOn y B X := hx.comp (Equiv.swap_bijOn_self (iff_of_true hi hj))
  have hyi : y i = b := by rw [show y i = x j by simp [y],hxj]
  have hyj : y j = a := by rw [show y j = x i by simp [y],hxi]
  have hh (k : α) (_ : k ∈ B) (hkj : k ≠ j) :
      R.cl (half B σ k (x k)) = R.cl (half B σ k (y k)) := by
    by_cases hki : k = i
    · subst k; rw [hxi,hyi]; exact he
    simp only [y,comp_apply,Equiv.swap_apply_of_ne_of_ne hki hkj]
  obtain ⟨u,hu,hux⟩ := O.blocker hY hn (hf.matched hx)
  obtain ⟨v,hv,hvy⟩ := O.blocker hY hn (hf.matched hy)
  obtain rfl := O.blocker_eq hY (hf.matched hx) hj hu hv hux hvy hh
  have hh' := (O.same_direction (hf.matched hy) hvy (hY.nonloop hu) hj).trans
    (O.same_direction (hf.matched hx) hux (hY.nonloop hu) hj).symm
  rw [hyj,hxj] at hh'
  exact hj' hh'

end Orbit
end Rota.Delta
