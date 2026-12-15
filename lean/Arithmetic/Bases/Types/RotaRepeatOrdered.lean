import Arithmetic.Bases.Types.RotaRepeatEqual

/-! Choosing the order and verifying the two interval conditions. -/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Repeat
open Binary

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    {R : Rank α} {A B C D X Y : Finset α} {P Q : ι → Finset α}
    {n m a b c d u v s t l : ℕ}

lemma interval (ha : a ≤ 2*m) (hb : b ≤ 2*m) (hl : (a+1)/2 + (b+1)/2 + c ≤ 2*m)
    (hh : 2*m ≤ min a m + min b m + c) :
    ∃ u v, u ≤ a ∧ a ≤ 2*u ∧ u ≤ m ∧ v ≤ b ∧ b ≤ 2*v ∧ v ≤ m ∧ u+v+c=2*m := by
  let u := max ((a+1)/2) (2*m-c-min b m)
  refine ⟨u,2*m-c-u,?_⟩
  unfold u
  omega

lemma ordered_mixed (hm : 2 ≤ m) (ha : a ≤ 2*m) (hb : b ≤ 2*m) (hs : a+b+c+d=4*m)
    (hl : (a+1)/2 + (b+1)/2 + c ≤ 2*m)
    (hh : 2*m ≤ min a m + min b m + c)
    (hr : Bound R (4*m)) (hA : Basis R (4*m) A) (hB : Basis R (4*m) B)
    (hC : Basis R (4*m) C) (hD : Basis R (4*m) D) : Four R (4*m) A B C D a b c d := by
  obtain ⟨u,v,ha,ha',hu,hb,hb',hv,hc⟩ := interval ha hb hl hh
  rw [show 4*m = 2*(2*m) by omega] at hs hr hA hB hC hD ⊢
  exact four_mixed (by omega) hs ha ha' hu hb hb' hv hc hr hA hB hC hD

lemma ordered_four (hm : 2 ≤ m) (hs : a+b+c+d=4*m)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 2*m)
    (hr : Bound R (4*m)) (hA : Basis R (4*m) A) (hB : Basis R (4*m) B)
    (hC : Basis R (4*m) C) (hD : Basis R (4*m) D) : Four R (4*m) A B C D a b c d := by
  by_cases h : a+b ≤ d
  · rw [show 4*m = 2*(2*m) by omega] at hs hr hA hB hC hD ⊢
    exact (four_large (by omega) (by omega) hd h hr hA hC hB hD).bc
  by_cases h₁ : c < d
  · exact ordered_mixed hm (by omega) (by omega) hs (by omega) (by omega) hr hA hB hC hD
  by_cases h₂ : b < c
  · exact (ordered_mixed hm (by omega) (by omega) (by omega) (by omega) (by omega) hr hA hC hB hD).bc
  by_cases h₃ : a < b
  · exact (ordered_mixed hm (by omega) (by omega) (by omega) (by omega) (by omega) hr hB hC hA hD).bc.ab
  rw [show a = m by omega, show b = m by omega, show c = m by omega, show d = m by omega]
  exact four_equal hm hr hA hB hC hD

lemma sort_last (hm : 2 ≤ m) (hs : a+b+c+d=4*m)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 2*m) (hd : d ≤ 2*m)
    (hr : Bound R (4*m)) (hA : Basis R (4*m) A) (hB : Basis R (4*m) B)
    (hC : Basis R (4*m) C) (hD : Basis R (4*m) D) : Four R (4*m) A B C D a b c d := by
  by_cases h : c ≤ d
  · exact ordered_four hm hs hab hbc h hd hr hA hB hC hD
  by_cases h' : b ≤ d
  · exact (ordered_four hm (by omega) hab h' (by omega) hc hr hA hB hD hC).cd
  by_cases h'' : a ≤ d
  · exact (ordered_four hm (by omega) h'' (by omega) hbc hc hr hA hD hB hC).bc.cd
  exact (ordered_four hm (by omega) (by omega) hab hbc hc hr hD hA hB hC).ab.bc.cd

lemma sort_third (hm : 2 ≤ m) (hs : a+b+c+d=4*m)
    (hab : a ≤ b) (hb : b ≤ 2*m) (hc : c ≤ 2*m) (hd : d ≤ 2*m)
    (hr : Bound R (4*m)) (hA : Basis R (4*m) A) (hB : Basis R (4*m) B)
    (hC : Basis R (4*m) C) (hD : Basis R (4*m) D) : Four R (4*m) A B C D a b c d := by
  by_cases h : b ≤ c
  · exact sort_last hm hs hab h hc hd hr hA hB hC hD
  by_cases h' : a ≤ c
  · exact (sort_last hm (by omega) h' (by omega) hb hd hr hA hC hB hD).bc
  exact (sort_last hm (by omega) (by omega) hab hb hd hr hC hA hB hD).ab.bc

theorem four_quarters (hm : 2 ≤ m) (hs : a+b+c+d=4*m)
    (ha : a ≤ 2*m) (hb : b ≤ 2*m) (hc : c ≤ 2*m) (hd : d ≤ 2*m)
    (hr : Bound R (4*m)) (hA : Basis R (4*m) A) (hB : Basis R (4*m) B)
    (hC : Basis R (4*m) C) (hD : Basis R (4*m) D) : Four R (4*m) A B C D a b c d := by
  rcases le_total a b with h|h
  · exact sort_third hm hs h hb hc hd hr hA hB hC hD
  · exact (sort_third hm (by omega) h ha hc hd hr hB hA hC hD).ab

end Rota.Repeat
