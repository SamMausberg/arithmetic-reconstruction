import Arithmetic.Bases.FinalRow.RotaFieldFour

/-!
# Rectangles with equal diagonal entries

If two diagonal entries agree but the corresponding ratios differ, all
other ratios times their diagonal entries coincide. For constant diagonal
this forces four equal ratios.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5.Two

variable {K : Type*} [Field K] {X Y : Frame K}

omit [Field K] in
theorem four_of_complement {z : Vec K} (hn : ¬ Uniform z)
    (h : ∀ i j, z i ≠ z j → ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → z k = z l) :
    ∃ p, Four z p := by
  unfold Uniform at hn
  push Not at hn
  obtain ⟨i, j, hij⟩ := hn
  obtain ⟨k, hki, hkj, _⟩ := avoid_three i j j
  obtain ⟨l, hli, hlj, hlk⟩ := avoid_three i j k
  have he (d : Idx) (hdi : d ≠ i) (hdj : d ≠ j) : z d = z k :=
    h i j hij d k hdi hdj hki hkj
  refine ⟨z k, ?_⟩
  by_cases hi : z i = z k
  · apply four_of_off (i := j)
    intro d hd
    by_cases hdi : d = i
    · rw [hdi, hi]
    exact he d hdi hd
  have hj : z j = z k := by
    have hji : j ≠ i := fun e ↦ hij (congrArg z e.symm)
    exact (h i k hi j l hji hkj.symm hli hlk).trans (he l hli hlj)
  apply four_of_off (i := i)
  intro d hd
  by_cases hdj : d = j
  · rw [hdj, hj]
  exact he d hd hdj

variable (h2 : (2 : K) = 0) (ht : Twisted X Y) {a : Idx} (ha : Solid (X.x a))
include h2 ht ha

theorem equal_complement {b i j : Idx} (he : X.profile a i = X.profile a j)
    (hn : ratio X Y a b i ≠ ratio X Y a b j)
    (k l : Idx) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    ratio X Y a b k * X.profile a k = ratio X Y a b l * X.profile a l := by
  obtain ⟨m, hm, hl⟩ := slope h2 ht ha
  have hw : weight X Y a b i ≠ weight X Y a b j := by
    intro he'
    have hh : m * (ratio X Y a b i + total (ratio X Y a b)) =
        m * (ratio X Y a b j + total (ratio X Y a b)) := by
      rw [← hl b i, ← hl b j, rho, rho, he, he']
    exact hn (add_right_cancel (mul_left_cancel₀ hm hh))
  have hr := ht a b i j k l hki.symm hli.symm hkj.symm hlj.symm
  simp_rw [mix_rat h2 ht ha, he] at hr
  apply mul_left_cancel₀ (sub_ne_zero.mpr hw)
  linear_combination hr

theorem ratio_four (hs : Same (X.profile a)) (b : Idx) : ∃ p, Four (ratio X Y a b) p := by
  apply four_of_complement (ratio_not_uniform h2 ht ha b)
  intro i j hn k l hki hkj hli hlj
  simpa only [hs k, hs l, mul_one] using
    equal_complement h2 ht ha ((hs i).trans (hs j).symm) hn k l hki hkj hli hlj

theorem scale_off (hs : Same (X.profile a)) {b i : Idx} {t : K} (hb : Solid (Y.x b))
    (hp : Pattern (Y.profile b) i t) :
    ∃ c : K, ∀ j, j ≠ i → Y.x b j = c * X.x a j := by
  obtain ⟨p, hq⟩ := ratio_four h2 ht ha hs b
  obtain ⟨_, _, _, hy⟩ := major_profiles h2 ht ha hb hq.major
  have hi := hp.avoids hq.major hy
  have hje (j : Idx) (hj : j ≠ i) : ratio X Y a b j = p := by
    have hc := card_compl5 (level (ratio X Y a b) p)
    unfold Four at hq
    have hd : #(level (ratio X Y a b) p)ᶜ ≤ 1 := by omega
    by_contra he
    exact hj (card_le_one_iff.mp hd (by simp [he]) (mem_compl.mpr hi))
  refine ⟨p * overlap X Y a b, ?_⟩
  intro j hj
  rw [ratio_val h2 ht ha b j, hje j hj]
  ring

end Rota.Field5.Two
