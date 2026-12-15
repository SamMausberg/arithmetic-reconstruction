import Arithmetic.Bases.Exchanges.RotaRouteRepair

/-! # Flexible exchanges preserving clean columns -/

noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H W : Set α} {x y z : α}

variable [Fintype α] [Fintype ι]

namespace Data
variable (h : Data M c p P n d μ W)
include h

lemma flex_helper (hX : Layout c X) (hc : Clean p X) (hwc : Guard M P W X) (hs : S.ncard ≤ n/100)
    (hj : ¬ M.IsBase (col X j)) (hl : Four.thin n H) :
    ∃ i l, l ∉ S ∧ l ≠ j ∧ ¬ P i j ∧ ¬ P i l ∧ active M X j i ∧
      X i l ∉ H ∧ Four.flex M X n l i ∧ Clean p (turn X i j l) := by
  let A := {x | ∃ i l, X i l = x ∧ p (X i j) ∈ seen p X l}
  have ha : A.ncard ≤ n*μ := by
    rw [← sum_rows hX A]
    refine le_trans (Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦ μ) ?_) (by simp [h.rows])
    intro i _
    refine (Set.ncard_le_ncard ?_).trans (h.clash hX (p (X i j)))
    rintro l ⟨i',l',he,hcl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hX.1.1 (a₁ := (i',l')) (a₂ := (i,l)) he)
    exact hcl
  let B := p ⁻¹' seen p X j
  have hb : B.ncard ≤ μ*n := h.seen_mass _ _
  let C := Set.univ \ (H ∪ A ∪ B)
  by_contra hn
  have hcount : ∀ l ∉ insert j S, {i | X i l ∈ C}.ncard ≤ 26*d := by
    intro l hls
    let U := {i | P i j} ∪ {i | P i l} ∪ {i | ¬ active M X j i} ∪ {i | ¬ Four.flex M X n l i}
    have hu : U.ncard ≤ 2*d + 2*d + d + 21*d :=
      union_bound (union_bound (union_bound (h.freeze j) (h.freeze l))
        (h.inactive hX hc hwc hj).le) (h.nonflex_count hX hc hwc l)
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite U)) (hu.trans (by omega))
    intro i hi
    by_contra hn'
    simp only [U,Set.mem_union,Set.mem_setOf_eq,not_or,not_not] at hn'
    obtain ⟨⟨⟨hfj,hfl⟩,ha⟩,hf⟩ := hn'
    exact hn ⟨i,l,fun h ↦ hls (Or.inr h),fun h ↦ hls (Or.inl h),hfj,hfl,ha,
      fun he ↦ hi.2 (Or.inl (Or.inl he)),hf,
      hc.turn_clean (fun he ↦ hi.2 (Or.inr he))
        (fun he ↦ hi.2 (Or.inl (Or.inr ⟨i,l,rfl,he⟩)))⟩
  have hu := column_budget hX h.rows C (insert j S) hcount
  have he : C.ncard + (H ∪ A ∪ B).ncard = n^2 := by
    unfold C
    rw [Set.ncard_diff_add_ncard_of_subset (Set.subset_univ _),Set.ncard_univ,
      Nat.card_eq_fintype_card,h.labels]
  have hv : (H ∪ A ∪ B).ncard ≤ H.ncard + n*μ + μ*n :=
    union_bound (union_bound (le_refl _) ha) hb
  have hw : 4*((insert j S).ncard + 26*d) ≤ n := by
    have := Set.ncard_insert_le j S
    have := h.huge
    have := h.large
    omega
  unfold Four.thin at hl
  nlinarith only [hl,he,hv,hu,Nat.mul_le_mul_right n hw,Nat.mul_le_mul_right n h.low]

lemma gain (hY : Layout c Y) (hZ : Layout c Z)
    (hap : Apart Y Z j i) (ha : active M Y j i)
    (hgoal : Aim M Y j T H) (ho : Z i j ∉ H) :
    Gain M Y Z j T := by
  by_cases hz : Z i j ∈ face M Y j i
  · have hm := hz
    have hsp := (hap.span_eq hY hZ hm).trans (active_closure ha).symm
    refine Gain.expose ?_ hsp ?_ (fun _ _ hn => (hap.retain hY hZ hm hn).2)
    · simpa only [rk_closure] using (congrArg (rk M) hsp).symm
    rcases hgoal with hs | ⟨k,hk,hface⟩
    · exact (ho (hs ((active_closure ha).symm ▸ hz))).elim
    refine ⟨k,hk,by_contradiction ?_⟩
    intro hn
    have hy := hface (hap.retain hY hZ hm hn).1
    exact ho hy
  · apply Gain.increase
    have hr : rk M (col Y j) = rk M (rest Y j i) :=
      (congrArg (rk M) (col_eq_insert _ _ _)).trans (rank_mem ha)
    rw [hr,col_eq_insert Z j i,hap.rest_eq hY hZ,rank_out (h.every _) hz]
    exact Nat.lt_succ_self _

end Data

end Rota.Girth.Route
