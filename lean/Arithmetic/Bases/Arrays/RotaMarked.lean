import Arithmetic.Bases.Exchanges.RotaTreeMarks
import Arithmetic.Bases.Exchanges.RotaTreeState

/-!
# Simultaneous placement for an arbitrary budget of marked entries
-/
noncomputable section
namespace Rota.Girth
open Matroid Set Pivot

variable {α ι : Type*} [Fintype α] [Fintype ι]
  {M : Matroid α} {c : α → ι} {W : Set α} {n d q : ℕ}

structure Marked (M : Matroid α) (c : α → ι) (W : Set α) (n d q : ℕ) where
  A : ι → ι → α
  P : ι → ι → Prop
  F : ι → Set α
  Z : ι → Set α
  layout : Layout c A
  thin : ∀ j, {i | P i j}.ncard ≤ 2*d
  rigid : ∀ i, {j | P i j}.ncard ≤ 2*d
  clean : ∀ j, M.Indep {x | ∃ i, P i j ∧ A i j = x}
  marked : W ⊆ {x | ∃ i j, P i j ∧ A i j = x}
  full : ∀ j H, (∀ i, P i j → A i j ∈ H) → rk M (F j ∪ H) = n
  labelled : ∀ i l, P i l → ∀ j, A i l ∈ Z j
  forbidden : ∀ i j, P i j → ∀ x, c x = i → x ∈ Z j
  closed : ∀ j, Closed M (F j)
  spread : ∀ j, Spread M (F j) (Z j) n d q
  mass : ∀ j, n^2 ≤ 2 * (F j \ Z j).ncard

theorem Marked.existence (S : MarkedBatch M c W n d q)
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hc : ∀ i, M.IsBase {x | c x = i}) : Nonempty (Marked M c W n d q) := by
  have hrow (i : ι) : (fiber c i).ncard = Fintype.card ι :=
    (base_sizes hM hr (hc i)).trans hι.symm
  obtain ⟨g,hg,hblock,hQ⟩ := S.batch.pack
  obtain ⟨A,hA,hgA⟩ := layout_prescribed hrow S.row g hg
  let P (i j : ι) := ∃ z : S.batch.D i, g i z = j
  have hf (j : ι) : LiftBase M (S.batch.F j) (2*d) {x | ∃ i, P i j ∧ A i j = x} := by
    convert hQ j using 1
    ext x
    constructor
    · rintro ⟨i,⟨z,rfl⟩,rfl⟩
      exact ⟨i,z,rfl,(hgA i z).symm⟩
    · rintro ⟨i,z,rfl,rfl⟩
      exact ⟨i,⟨z,rfl⟩,hgA i z⟩
  refine ⟨⟨A,P,S.batch.F,S.Z,hA,?_,?_,fun j => (hf j).1,?_,?_,?_,?_,
    S.closed,S.spread,S.mass⟩⟩
  · intro j
    rw [← Set.ncard_image_of_injOn ((layout_inj hA j).injOn (s := {i | P i j}))]
    exact (hf j).2.1.le
  · intro i
    change (Set.range (g i)).ncard ≤ 2*d
    rw [← Set.image_univ]
    refine le_trans Set.ncard_image_le ?_
    rw [Set.ncard_univ,Nat.card_coe_set_eq]
    exact (S.batch.base i).2.1.le
  · intro x hx
    let z : S.batch.D (c x) := ⟨x,S.marked x hx⟩
    exact ⟨c x,g (c x) z,⟨z,rfl⟩,hgA _ z⟩
  · intro j H hh
    have hsub : {x | ∃ i, P i j ∧ A i j = x} ⊆ H := by
      rintro _ ⟨i,hi,rfl⟩
      exact hh i hi
    apply le_antisymm ((rk_mono M (Set.subset_univ _)).trans_eq hr)
    exact (hr.symm.trans (hf j).2.2.symm).le.trans
      (rk_mono M (Set.union_subset_union_right _ hsub))
  · rintro i _ ⟨z,rfl⟩ j
    rw [hgA]
    exact S.reserved _ _ z.property
  · rintro i _ ⟨z,rfl⟩ x hx
    exact S.blocked _ _ (hblock i z) hx

omit [Fintype α] [Fintype ι] in
lemma Marked.ignored (D : Marked M c W n d q) (j : ι) : W ⊆ D.Z j := by
  intro x hx
  obtain ⟨i,l,hp,rfl⟩ := D.marked hx
  exact D.labelled i l hp j

end Rota.Girth
