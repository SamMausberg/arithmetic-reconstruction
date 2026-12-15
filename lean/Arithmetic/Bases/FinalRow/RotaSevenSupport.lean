import Arithmetic.Bases.FinalRow.RotaSevenDiscrepancy

/-! Overlap of two diagonal supports forces the same two positions. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}
namespace Ray
variable {v w z : Ray K} {i j k l : Idx}

lemma Collision.diff (h : Collision v w i) : ∃ j, ¬ v.agree w j := by
  by_contra! hh
  have he := v.of_all_agree w hh
  exact h.self (by simpa only [he] using h.off)

lemma Collision.out (h : Collision v w i) (hd : ¬ v.agree w j) (hk : k ≠ j) (hi : k ≠ i) :
    ¬ v.live k := by
  intro hv
  have ha := h.unique hd hk
  have hw : w.live k := by
    rw [live,← ha.1,← ha.2]
    exact hv
  have hn : ¬ v.Same w k j := by
    intro he
    rw [Same,← ha.1,← ha.2] at he
    exact hd ⟨mul_right_cancel₀ hv.1 he.1,mul_right_cancel₀ hv.2 he.2⟩
  obtain ⟨l,li,lj,lk⟩ := spare i j k
  have e := (h.local_zero k j l hk lk.symm lj.symm hv hw hn).1
  have f := h.equation hd li.symm lj.symm
  have hc : v.prod w k = 1 := add_right_cancel (add_right_cancel (e.trans f.symm))
  have hj : i ≠ j := by
    rintro rfl
    exact hd (v.unit_agree w h.first h.second)
  have hf (a : Idx) (ha : a ≠ j) : v.prod w a = 1 := by
    by_cases hn : a = i
    · subst a
      exact v.prod_one w h.first h.second
    exact (add_left_cancel ((h.equation hd (Ne.symm hn) ha.symm).trans
      (h.equation hd hi.symm hk.symm).symm)).trans hc
  have hs (a : Idx) (ha : a ≠ j) : v.prod v a = 1 := by
    rw [prod,(h.unique hd ha).1]
    exact hf a ha
  have ht (a : Idx) (ha : a ≠ j) : w.prod w a = 1 := by
    rw [prod,← (h.unique hd ha).2]
    exact hf a ha
  have h0 := h.off
  rw [total,sum_constant _ j _ hf] at h0
  rw [hf l lj] at f
  have h4 : (2 : K) * 2 = 0 := by linear_combination h0 - f
  have h2 : (2 : K) = 0 := (mul_self_eq_zero.mp h4)
  have h6 : (6 : K) * 1 = 0 := by linear_combination 3*h2
  rw [h6,add_zero] at h0
  have hvv := h.self
  have hww := h.other
  rw [total,sum_constant _ j _ hs,h6,add_zero] at hvv
  rw [total,sum_constant _ j _ ht,h6,add_zero] at hww
  exact mul_ne_zero hvv hww (by rw [v.prod_comm w,h0,zero_mul])

lemma Collision.cross (h : Collision v w i) (hd : ¬ v.agree w j) : v.prod w j = -1 := by
  obtain ⟨k,hki,hkj,_⟩ := spare i j j
  have he := h.equation hd hki.symm hkj.symm
  have hh : v.prod v k = 0 := by
    by_contra hn
    exact h.out hd hkj hki (v.live_iff.mpr hn)
  have hw : v.prod w k = v.prod v k := by rw [prod,← (h.unique hd hkj).1]; rfl
  rw [hw,hh,add_zero] at he
  exact eq_neg_of_add_eq_zero_right he

lemma Collision.support (h : Collision v w i) (hd : ¬ v.agree w j) :
    i ≠ j ∧ {r | v.live r} = {i,j} ∧ {r | w.live r} = {i,j} := by
  have hd' : ¬ w.agree v j := fun he => hd ⟨he.1.symm,he.2.symm⟩
  have he : v.prod v j * w.prod w j ≠ 0 := by
    rw [prod_comm,h.cross hd,h.symm.cross hd']
    exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact hd (v.unit_agree w h.first h.second)
  · ext k
    simp only [mem_setOf_eq,mem_insert_iff,mem_singleton_iff]
    constructor
    · intro hk
      by_contra! hn
      exact h.out hd hn.2 hn.1 hk
    rintro (rfl|rfl)
    · exact v.live_of_unit h.first
    exact v.live_iff.mpr (left_ne_zero_of_mul he)
  ext k
  simp only [mem_setOf_eq,mem_insert_iff,mem_singleton_iff]
  constructor
  · intro hk
    by_contra! hn
    exact h.symm.out hd' hn.2 hn.1 hk
  rintro (rfl|rfl)
  · exact w.live_of_unit h.second
  exact w.live_iff.mpr (right_ne_zero_of_mul he)

end Ray
end Rota.Seven
