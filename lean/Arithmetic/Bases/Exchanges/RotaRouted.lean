import Arithmetic.Bases.Exchanges.RotaRouteSplit
import Arithmetic.Bases.Exchanges.RotaRouteSupport

/-!
# High girth with bounded multiplicity in every row

There is no bound on the number of repeated points per row.
The multiplicity bound may be dropped for a uniform restriction.
-/
noncomputable section
namespace Rota.Girth
open Set Matroid

variable {β ι : Type*} [Fintype ι] {n d μ : ℕ}

open Route

theorem routed (N : Matroid β) (B : ι → Set β) (W : Set β)
    (hbig : 100000000*d ≤ n) (hι : Fintype.card ι = n)
    (hr : N.eRank = n) (hB : ∀ i, N.IsBase (B i))
    (hW : ∀ i, (W ∩ B i).ncard ≤ d)
    (hmult : ∀ b ∉ W, 5 * {i | b ∈ B i}.ncard ≤ n ∨ d = 0)
    (hh : ∀ C ⊆ ⋃ i, B i, N.IsCircuit C → C.ncard ≤ n-d → C ⊆ W) :
    Rearrangement N B := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact ⟨Sigma.fst,fun i => isEmptyElim i,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  | inr h =>
    have hf (i : ι) : (B i).Finite := Set.encard_ne_top_iff.mp
      (by rw [(hB i).encard_eq_eRank,hr]; simp)
    letI (i : ι) := (hf i).fintype
    have hM : (N.comap (point (B := B))).E = Set.univ := by
      ext x
      exact iff_of_true ((hB x.1).subset_ground x.2.property) (Set.mem_univ _)
    have hr' : rk (N.comap (point (B := B))) Set.univ = n := by
      rw [rk,← hM,Matroid.eRk_ground,lift_rank hB,hr,ENat.toNat_coe]
    let μ := if d = 0 then n else n/5
    have hμ : 5*μ ≤ n ∨ d = 0 := by unfold μ; split <;> omega
    have hu : 1 ≤ μ := by
      have : 0 < n := hι ▸ Fintype.card_pos
      unfold μ
      split <;> omega
    have hm (b : β) (hb : b ∉ W) : {i | b ∈ B i}.ncard ≤ μ := by
      have hcard := Set.ncard_le_ncard (Set.subset_univ {i | b ∈ B i})
      rw [Set.ncard_univ,Nat.card_eq_fintype_card,hι] at hcard
      have := hmult b hb
      unfold μ
      split <;> omega
    apply descend_rows hB
    apply Solved.packing
    refine Route.solve ?_ hbig hμ hι hM hr' (lift_rows hB) (splitName.mult hu hm)
      ?_ ?_ (mark_bound hW) (splitName.high hB hh)
    · intro _ _ _ _ _ _ _ _ _ h
      exact h.support
    · intro x y he hp
      exact point_inj_row B y.1 he rfl (splitName.point_eq hp)
    intro x y hp
    rw [Matroid.comap_closure_eq,Set.mem_preimage,Set.image_singleton,splitName.point_eq hp]
    exact N.mem_closure_of_mem rfl (Set.singleton_subset_iff.mpr ((hB y.1).subset_ground y.2.property))

theorem bounded_repetition (M : Matroid β) (B : ι → Set β)
    (hbig : 100000000*d ≤ n) (hι : Fintype.card ι = n)
    (hr : M.eRank = n) (hB : ∀ i, M.IsBase (B i))
    (hmult : ∀ b, 5 * {i | b ∈ B i}.ncard ≤ n ∨ d = 0)
    (hg : ∀ A ⊆ ⋃ i, B i, A.ncard ≤ n-d → M.Indep A) : Rearrangement M B := by
  refine routed M B ∅ hbig hι hr hB (by simp) (fun b _ => hmult b) ?_
  intro C hc hdep hs
  exact (hdep.not_indep (hg _ hc hs)).elim

end Rota.Girth
