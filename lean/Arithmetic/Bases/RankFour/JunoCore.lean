import Arithmetic.Bases.RankFour.JunoGrid

/-! Reduction of three rank-three lifts to the propositional bridge calculation. -/

noncomputable section
open Set
namespace Rota.Juno.Logic
open Rota.Delta

/-- The three finite deductions used below. -/
structure Deductions : Prop where
  first : ∀ {f : Vals}, Facts f → Normal f → f (good 0)
  align : ∀ {f : Vals}, Facts f → Normal f → AllGood f → Aligned f
  two : ∀ {f : Vals}, Facts f → Normal f → AllGood f → Aligned f →
    f (own 1 0) ∨ f (own 2 0)

variable {α : Type*} [Finite α] {R : Rank α} {N : I → Rank α}
  {g : Grid α} {S : I → Set α}

structure Problem (R : Rank α) (N : I → Rank α) (S : I → Set α) : Prop where
  low : R univ = 2
  high : ∀ i, N i univ = 3
  lifts : ∀ i, ∃ u, R = (N i).over {u}
  bases : ∀ i, (N i).Base (S i)
  failure : ¬ Rainbow3 N S

def Distinct (R : Rank α) (T : Set α) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → R {x,y} = 2

omit [Finite α] in
lemma full_row {f : I → α} {T : Set α} (h : BijOn f univ T) :
    Full R f ↔ Distinct R T := by
  constructor
  · intro hf x hx y hy hn
    obtain ⟨i,_,rfl⟩ := h.surjOn hx
    obtain ⟨j,_,rfl⟩ := h.surjOn hy
    exact hf i j (fun he ↦ hn (he ▸ rfl))
  · intro ht i j hn
    exact ht _ (h.mapsTo (mem_univ i)) _ (h.mapsTo (mem_univ j)) (fun he ↦
      hn (h.injOn (mem_univ _) (mem_univ _) he))

namespace Problem

variable (pbl : Problem R N S)

omit [Finite α] in
lemma relabel (h : Problem R N S) (e : Equiv.Perm I) : Problem R (N ∘ e) (S ∘ e) where
  low := h.low
  high i := h.high (e i)
  lifts i := h.lifts (e i)
  bases i := h.bases (e i)
  failure := no_relabel h.failure e

include pbl
omit [Finite α] in
lemma card (i : I) : (S i).ncard = 3 :=
  ((N i).base_ncard (pbl.bases i)).trans (pbl.high i)

omit [Finite α] in
lemma proj (i : I) : R (S i) = 2 := by
  have h₁ := R.max (S i)
  rw [pbl.low] at h₁
  obtain ⟨u,hu⟩ := pbl.lifts i
  rw [hu] at h₁ ⊢
  have h₂ := (N i).over_add {u} (S i)
  have h₃ := (N i).mono (show S i ⊆ {u} ∪ S i from subset_union_right)
  have h₄ := (N i).singleton u
  rw [(pbl.bases i).1,pbl.high] at h₃
  omega

lemma normalize : ∃ g : Grid α, (∀ i, BijOn (g i) univ (S i)) ∧
    (∀ i, Ordered R (g i)) ∧ Facts (val R N g) ∧ Normal (val R N g) := by
  obtain ⟨g,hg,ho,hc⟩ := choose_grid pbl.card pbl.proj
  exact ⟨g,hg,ho,model pbl.high pbl.lifts pbl.bases pbl.failure hg,grid_normal N ho hc⟩

lemma row_zero (logic : Deductions) : Distinct R (S 0) := by
  obtain ⟨g,hg,ho,ht,hs⟩ := pbl.normalize
  have hh := (val_good R N g 0).mp (logic.first ht hs)
  exact (full_row (hg 0)).mp ((ho 0).full hh)

lemma all_rows (logic : Deductions) (i : I) : Distinct R (S i) := by
  simpa only [Function.comp_apply,Equiv.swap_apply_left] using
    (pbl.relabel (Equiv.swap 0 i)).row_zero logic

lemma quant (logic : Deductions) (hg : ∀ i, BijOn (g i) univ (S i)) :
    AllGood (val R N g) := by
  intro r
  rw [val_good]
  exact (full_row (hg _)).mpr (pbl.all_rows logic _) 0 2 (by decide)

lemma zero_properties (logic : Deductions) :
    (∀ j, ∀ x ∈ S 0, ∃ y ∈ S j, R {x,y} < 2) ∧
    (∃ j, j ≠ 0 ∧ (N j).Base (S 0)) := by
  obtain ⟨g,hg,_,ht,hs⟩ := pbl.normalize
  have hg' := pbl.quant logic hg
  have he := logic.align ht hs hg'
  constructor
  · intro j x hx
    obtain ⟨k,_,rfl⟩ := (hg 0).surjOn hx
    refine ⟨g j k,(hg j).mapsTo (mem_univ k),?_⟩
    have hk (m : Nat) : R {g 0 k,g (f3 (1+m%2)) k} ≠ 2 := by
      have h := he m k.val
      rw [val_q,lab_cell,lab_cell,f3_val] at h
      exact h
    have hpair := R.pair (g 0 k) (g j k)
    refine lt_of_le_of_ne hpair ?_
    rcases cases3 j with rfl|rfl|rfl
    · exact fun h ↦ R.ind_pair_ne h rfl
    · exact hk 0
    · exact hk 1
  · have hh := logic.two ht hs hg' he
    rw [val_own,val_own] at hh
    have step (j : I) (hj : j ≠ 0) (h : N j {g 0 0,g 0 1,g 0 2} = 3) :
        ∃ j, j ≠ 0 ∧ (N j).Base (S 0) := by
      rw [← bij3 (hg 0)] at h
      exact ⟨j,hj,h.trans (pbl.high _).symm,h.trans (pbl.card _).symm⟩
    exact hh.elim (step 1 (by decide)) (step 2 (by decide))

lemma all_properties (logic : Deductions) (i : I) :
    (∀ j, ∀ x ∈ S i, ∃ y ∈ S j, R {x,y} < 2) ∧
    (∃ j, j ≠ i ∧ (N j).Base (S i)) := by
  let e := Equiv.swap (0 : I) i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  obtain ⟨h₁,h₂⟩ := (pbl.relabel e).zero_properties logic
  simp only [Function.comp_apply,he] at h₁ h₂
  constructor
  · intro j
    simpa only [Equiv.apply_symm_apply] using h₁ (e.symm j)
  · obtain ⟨j,hj,hb⟩ := h₂
    exact ⟨e j,(show e j ≠ i by rw [← he]; exact e.injective.ne hj),hb⟩

end Problem

theorem bridge_reduction (logic : Deductions) (α : Type*) [Finite α] : BridgeStatement α := by
  intro N R S hr hn hq hs hb
  have h : Problem R N S := ⟨hr,hn,hq,hs,hb⟩
  exact ⟨h.all_rows logic,fun i ↦ (h.all_properties logic i).1,
    fun i ↦ (h.all_properties logic i).2⟩

end Rota.Juno.Logic
