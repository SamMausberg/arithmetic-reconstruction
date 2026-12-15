import Arithmetic.Bases.Types.RotaSageComplete

/-! Equal division within each old batch according to child sizes. -/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Sage
open Binary Repeat

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    {A X : Finset α} {P : ι → Finset α} {Q : κ → Finset α}
    {f : κ → ι} {w : ι → ℕ} {v : κ → ℕ} {t : ℕ}

omit [DecidableEq α] [Fintype κ] in
private lemma divide_set [Nonempty κ] (S : Finset κ) (d : κ → ℕ) (h : X.card = ∑ j ∈ S, d j) :
    ∃ g : α → κ, (∀ x ∈ X, g x ∈ S) ∧ ∀ j ∈ S, (X.filter (fun x ↦ g x = j)).card = d j := by
  let D := Σ j : ↥S, Fin (d j.val)
  have hc : Fintype.card ↥X = Fintype.card D := by
    rw [Fintype.card_coe,h]
    unfold D
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact sum_subtype S (p := fun j ↦ j ∈ S) (fun _ ↦ Iff.rfl) d
  let e : ↥X ≃ D := Fintype.equivOfCardEq hc
  let g (x : α) := if hx : x ∈ X then (e ⟨x,hx⟩).1.val else Classical.arbitrary κ
  have he (x : α) (hx : x ∈ X) : g x = (e ⟨x,hx⟩).1.val := dif_pos hx
  refine ⟨g,fun x hx ↦ (he x hx).symm ▸ (e ⟨x,hx⟩).1.property,?_⟩
  intro j hj
  let y : ↥S := ⟨j,hj⟩
  rw [← Set.ncard_coe_finset]
  have ht : {u : D | u.fst = y}.ncard = d j := by
    rw [Regular.sigma_card]
    simp [y]
  rw [← ht]
  refine Set.ncard_congr (fun x hx ↦ e ⟨x,(mem_filter.mp hx).1⟩) ?_ ?_ ?_
  · intro x hx
    exact Subtype.ext ((he x (mem_filter.mp hx).1).symm.trans (mem_filter.mp hx).2)
  · intro x y hx hy hxy
    exact congrArg Subtype.val (e.injective hxy)
  · intro u hu
    have hgu : g (e.symm u).val = j := by
      rw [he _ (e.symm u).property,Subtype.coe_eta,e.apply_symm_apply]
      exact congrArg Subtype.val (show u.fst = y from hu)
    exact ⟨(e.symm u).val,mem_filter.mpr ⟨(e.symm u).property,hgu⟩,e.apply_symm_apply _⟩

lemma Allocation.divide [Nonempty κ] (h : Allocation A P t w)
    (hw : ∀ i, (∑ j : κ with f j = i, v j) = w i) :
    ∃ Q : κ → Finset α, Allocation A Q t v ∧
      ∀ i x, x ∈ P i → ∃ j, f j = i ∧ x ∈ Q j := by
  let T (i : ι) := univ.filter fun j ↦ f j = i
  have hd (i : ι) : (P i).card = ∑ j ∈ T i, v j * t := by
    simp only [T, ← sum_mul, hw,h.size]
  choose g hg hc using fun i ↦ divide_set (T i) (fun j ↦ v j * t) (hd i)
  let Q (j : κ) := (P (f j)).filter (fun x ↦ g (f j) x = j)
  have hq (j : κ) (i : ι) (hj : f j = i) :
      Q j = (P i).filter (fun x ↦ g i x = j) := by subst i; rfl
  have hm (i : ι) (x : α) (hx : x ∈ P i) : f (g i x) = i :=
    (mem_filter.mp (hg i x hx)).2
  refine ⟨Q,⟨fun j ↦ (filter_subset _ _).trans (h.sub _),
    fun j ↦ hc (f j) j (by simp [T]),?_⟩,?_⟩
  · intro x hx
    rw [← h.count x hx]
    unfold freq
    rw [← sum_fiberwise univ f]
    refine sum_congr rfl fun i _ ↦ ?_
    change (∑ j ∈ T i, if x ∈ Q j then 1 else 0) = _
    by_cases hxi : x ∈ P i
    · rw [if_pos hxi,sum_eq_single_of_mem (g i x) (hg i x hxi)]
      · rw [hq _ i (hm i x hxi)]
        simp [hxi]
      · intro j hj hne
        rw [hq j i (mem_filter.mp hj).2]
        simp [Ne.symm hne]
    · rw [if_neg hxi]
      refine sum_eq_zero fun j hj ↦ ?_
      rw [hq j i (mem_filter.mp hj).2]
      simp [hxi]
  · intro i x hx
    refine ⟨g i x,hm i x hx,?_⟩
    rw [hq _ i (hm i x hx)]
    simp [hx]

end Rota.Sage
