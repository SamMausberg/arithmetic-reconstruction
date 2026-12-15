import Arithmetic.Bases.FinalRow.RotaFieldCFactor

/-! Compare the triangle equations before and after changing one
    column. The two alternatives must project to the same point on
    the first three coordinates. -/
open Matrix Set Function
open scoped Classical
noncomputable section
namespace Rota.Field5.Coordinate

variable {K : Type*} [Field K] {X : Mat K} {p q r s t : Idx}

lemma remaining (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ s t, p ≠ s ∧ p ≠ t ∧ q ≠ s ∧ q ≠ t ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t := by
  have hc : ({p,q,r} : Set Idx).ncard = 3 := ncard_eq_three.mpr ⟨p,q,r,hpq,hpr,hqr,rfl⟩
  have hn := ncard_add_ncard_compl ({p,q,r} : Set Idx)
  rw [hc,Nat.card_fin] at hn
  obtain ⟨s,t,hst,he⟩ := ncard_eq_two.mp
    (show ({p,q,r} : Set Idx)ᶜ.ncard = 2 by omega)
  have hs := he.symm.subset (mem_insert _ _)
  have ht := he.symm.subset (mem_insert_of_mem _ (mem_singleton _))
  simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at hs ht
  exact ⟨s,t,Ne.symm hs.1,Ne.symm ht.1,Ne.symm hs.2.1,Ne.symm ht.2.1,Ne.symm hs.2.2,Ne.symm ht.2.2,hst⟩

lemma fail (h : ¬ Prefix 1 1 1 X) (hb : bottom X p q ≠ 0)
    (hpr : p ≠ r) (hps : p ≠ s) (hpt : p ≠ t)
    (hqr : q ≠ r) (hqs : q ≠ s) (hqt : q ≠ t)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    triangle X r s t = 0 := by
  have hpq : p ≠ q := by
    rintro rfl
    exact hb (by unfold bottom; ring)
  have hi : Injective (![p,q,r,s,t] : Idx → Idx) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hpq,hpr,hps,hpt,hqr,hqs,hqt,hrs,hrt,hst,hpq.symm,hpr.symm,hps.symm,
        hpt.symm,hqr.symm,hqs.symm,hqt.symm,hrs.symm,hrt.symm,hst.symm]
  let π : Perm := Equiv.ofBijective ![p,q,r,s,t] (hi.bijective_of_nat_card_le (le_refl _))
  by_contra ht
  apply h
  refine ⟨row₀,row₁,row₂,π,?_⟩
  rw [split_det]
  exact mul_ne_zero hb ht

/-- The two columns agree on the top coordinates after scaling their
    middle entries to one. -/
def Same (X : Mat K) (p q : Idx) : Prop :=
  X 0 p * X 1 q = X 1 p * X 0 q ∧ X 2 p * X 1 q = X 1 p * X 2 q

lemma same_of_fail (hf : Full X)
    (h₁ : triangle X r s t = 0) (h₂ : triangle X q s t = 0)
    (h₃ : triangle X s r t = 0) (h₄ : triangle X s q t = 0) :
    Same X r q := by
  unfold triangle at *
  constructor
  · apply mul_right_cancel₀ (mul_ne_zero (hf 1 s) (hf 2 t))
    calc
      _ = (X 0 r * X 1 s * X 2 t) * X 1 q := by ring
      _ = (X 0 q * X 1 s * X 2 t) * X 1 r := by
        rw [sub_eq_zero.mp h₁,sub_eq_zero.mp h₂]; ring
      _ = _ := by ring
  · apply mul_right_cancel₀ (mul_ne_zero (hf 1 s) (hf 0 t))
    calc
      _ = (X 1 s * X 2 r * X 0 t) * X 1 q := by ring
      _ = (X 1 s * X 2 q * X 0 t) * X 1 r := by
        rw [← sub_eq_zero.mp h₃,← sub_eq_zero.mp h₄]; ring
      _ = _ := by ring

lemma same_of_switch (hf : Full X) (h : ¬ Prefix 1 1 1 X)
    (hb : bottom X p q ≠ 0) (hb' : bottom X p r ≠ 0)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : Same X r q := by
  obtain ⟨s,t,hps,hpt,hqs,hqt,hrs,hrt,hst⟩ := remaining hpq hpr hqr
  exact same_of_fail hf
    (fail h hb hpr hps hpt hqr hqs hqt hrs hrt hst)
    (fail h hb' hpq hps hpt hqr.symm hrs hrt hqs hqt hst)
    (fail h hb hps hpr hpt hqs hqr hqt hrs.symm hst hrt)
    (fail h hb' hps hpq hpt hrs hqr.symm hrt hqs.symm hst hqt)

end Rota.Field5.Coordinate
