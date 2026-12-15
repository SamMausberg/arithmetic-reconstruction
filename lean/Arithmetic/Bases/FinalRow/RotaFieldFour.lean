import Arithmetic.Bases.FinalRow.RotaFieldAxes

/-!
# Four equal diagonal entries

A unique three-position level would carry all the majority ratios and
would force a forbidden restriction of the opposite dual basis.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5.Two

variable {K : Type*} [Field K] {X Y : Frame K}

def Pattern (z : Vec K) (i : Idx) (t : K) : Prop :=
  t ≠ 1 ∧ z i = 1 ∧ ∀ j, j ≠ i → z j = t

def Same (z : Vec K) : Prop := ∀ i, z i = 1

def Varies (z : Vec K) (i : Idx) : Prop := ¬ ∃ p : K, ∀ j, j ≠ i → z j = p

theorem Pattern.unique {z : Vec K} {i j : Idx} {t u : K} (h : Pattern z i t)
    (h' : Pattern z j u) : i = j ∧ t = u := by
  have he : i = j := by
    by_contra hn
    exact h'.1 ((h'.2.2 i hn).symm.trans h.2.1)
  obtain ⟨k, hk⟩ := exists_ne i
  exact ⟨he, (h.2.2 k hk).symm.trans (h'.2.2 k (he ▸ hk))⟩

theorem Pattern.not_same {z : Vec K} {i : Idx} {t : K} (h : Pattern z i t) :
    ¬ Same z := by
  intro hs
  obtain ⟨j, hj⟩ := exists_ne i
  exact h.1 ((h.2.2 _ hj).symm.trans (hs j))

theorem Pattern.solid {z : Vec K} {i : Idx} {t : K} (h : Pattern z i t) (ht : t ≠ 0) :
    Solid z := by
  intro j
  by_cases he : j = i
  · rw [he, h.2.1]; exact one_ne_zero
  rw [h.2.2 j he]
  exact ht

theorem Pattern.major {z : Vec K} {i : Idx} {t : K} (h : Pattern z i t) :
    Major z t := (four_of_off h.2.2).major

theorem Pattern.avoids {z : Vec K} {i : Idx} {t : K} (h : Pattern z i t)
    {S : Finset Idx} {p : K} (hS : 3 ≤ #S) (hs : S ⊆ level z p) : i ∉ S := by
  have he : p = t := Major.unique (le_trans hS (card_le_card hs)) h.major
  intro hi
  exact h.1 (he.symm.trans ((mem_level.mp (hs hi)).symm.trans h.2.1))

variable (h2 : (2 : K) = 0) (ht : Twisted X Y) {a : Idx} (ha : Solid (X.x a))
include h2 ht ha

theorem profile_four (hy : ∃ b, Solid (Y.x b)) : ∃ t, Four (X.profile a) t := by
  obtain ⟨b, hb⟩ := hy
  by_contra! hn
  obtain ⟨p, hp⟩ := ratio_major h2 ht ha b
  obtain ⟨t, _, ht', _⟩ := major_profiles h2 ht ha hb hp
  let I := level (X.profile a) t
  have hI : #I = 3 := by
    have hi : 3 ≤ #I := le_trans hp (card_le_card ht')
    have he : ¬ 4 ≤ #I := hn t
    omega
  have hs (c : Idx) (hc : Solid (Y.x c)) :
      (∃ d : K, ∀ i ∈ I, Y.x c i = d * X.x a i) ∧ ∃ r : K, I ⊆ level (Y.profile c) r := by
    obtain ⟨q, hq⟩ := ratio_major h2 ht ha c
    obtain ⟨t', r, hx, hy⟩ := major_profiles h2 ht ha hc hq
    have he : t' = t :=
      Major.unique (le_trans hq (card_le_card hx)) (le_trans hp (card_le_card ht'))
    subst t'
    have hi : level (ratio X Y a c) q = I :=
      eq_of_subset_of_card_le hx (hI.le.trans hq)
    rw [hi] at hy
    refine ⟨ratio_scale h2 ht ha (p := q) ?_, r, hy⟩
    intro i hii
    exact mem_level.mp (hi.symm ▸ hii)
  have hi : ∃ i ∈ I, i ∈ axes Y := by
    by_contra! he
    have hd : #I + #(univ : Finset Idx) ≤ 6 := by
      apply Y.dim_one _ _ (X.x a)
      intro c _
      rcases column_type h2 ht.swap c with hc | ⟨j, hj⟩
      · exact (hs c hc).1
      refine ⟨0, ?_⟩
      intro i hii
      rw [zero_mul]
      exact hj.2 i (fun h ↦ he i hii (mem_axes.mpr ⟨c, h.symm ▸ hj⟩))
    rw [card5, hI] at hd
    omega
  obtain ⟨i, hiI, hia⟩ := hi
  have hd : #I + #(solids Y) ≤ 5 := by
    apply Y.flip.dim_zero
    intro c hc j hj
    have hc' := mem_solids.mp hc
    obtain ⟨r, hr⟩ := (hs c hc').2
    have hz : Y.profile c j = Y.profile c i :=
      (mem_level.mp (hr hj)).trans (mem_level.mp (hr hiI)).symm
    rw [Frame.profile, Frame.profile, zero_on_axes hc' hia, mul_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left (hc' j)
  have hY := solids_bound h2 ht.swap hb
  omega

theorem profile_shape (hy : ∃ b, Solid (Y.x b)) :
    Same (X.profile a) ∨ ∃ i t, Pattern (X.profile a) i t := by
  obtain ⟨t, ht'⟩ := profile_four h2 ht ha hy
  obtain ⟨i, hi⟩ := ht'.off
  have he : X.profile a i = 1 := (total_off h2 hi).symm.trans (X.trace a)
  by_cases h : t = 1
  · left
    intro j
    by_cases hj : j = i
    · exact hj.symm ▸ he
    exact (hi j hj).trans h
  exact Or.inr ⟨i, t, h, he, hi⟩

theorem major_avoids {i : Idx} {t : K} (hp : Pattern (X.profile a) i t)
    {b : Idx} (hb : Solid (Y.x b)) {p : K} (hq : Major (ratio X Y a b) p) :
    ratio X Y a b i ≠ p := by
  obtain ⟨_, _, hx, _⟩ := major_profiles h2 ht ha hb hq
  exact fun he ↦ hp.avoids hq hx (mem_level.mpr he)

theorem ratio_vary {i : Idx} {t : K} (hp : Pattern (X.profile a) i t)
    {b : Idx} (hb : Solid (Y.x b)) (hv : Varies (ratio X Y a b) i) :
    ∃ k p, k ≠ i ∧ ratio X Y a b k ≠ p ∧
      ∀ j, j ≠ i → j ≠ k → ratio X Y a b j = p := by
  obtain ⟨p, hq⟩ := ratio_major h2 ht ha b
  have hi := major_avoids h2 ht ha hp hb hq
  unfold Varies at hv
  push Not at hv
  obtain ⟨k, hki, hk⟩ := hv p
  refine ⟨k, p, hki, hk, ?_⟩
  intro j hji hjk
  by_contra hj
  have hc : 3 ≤ #(level (ratio X Y a b) p)ᶜ :=
    card_three_le (i := i) (j := k) (k := j) (by simp [hi]) (by simp [hk])
      (by simp [hj]) hki.symm hji.symm hjk.symm
  have he := card_compl5 (level (ratio X Y a b) p)
  unfold Major at hq
  omega

end Rota.Field5.Two
