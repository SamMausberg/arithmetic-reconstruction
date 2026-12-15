import Arithmetic.Bases.Packing.RotaWidth
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Combinatorics.Matroid.Minor.Contract

/-!
# Lifting a small-rank packing to a square

The width argument can be run on a different matroid, provided its bases
inside rainbow columns certify full rank after filling the missing rows.
The projected rows need only contain bases.
-/
namespace Rota
open Matroid

variable {α ι : Type*} [Fintype α] [Fintype ι]

/-- Extend any prescribed injection on a subrow to a bijection of the row. -/
theorem complete_row {δ : Type*} (eq : Fintype.card α = Fintype.card ι)
    (a : δ → α) (b : δ → ι) (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ g : α ≃ ι, ∀ x, g (a x) = b x := by
  classical
  let e := Fintype.equivOfCardEq eq
  let f := Equiv.ofInjective (e ∘ a) (e.injective.comp ha)
  let h := Equiv.ofInjective b hb
  let s := f.symm.trans h
  refine ⟨e.trans s.extendSubtype,fun x => ?_⟩
  change s.extendSubtype ((e ∘ a) x) = b x
  rw [s.extendSubtype_apply_of_mem _ (Set.mem_range_self (f := e ∘ a) x)]
  change (h (f.symm (f x))).val = b x
  rw [Equiv.symm_apply_apply]
  rfl

variable {M : Matroid α} {c : α → ι}

theorem extend_columns {B : ι → Set α}
    (hc : ∀ i, M.IsBase (fiber c i)) (hr : M.eRank = Fintype.card ι)
    (hB : ∀ i, B i ⊆ fiber c i)
    (g : Labels B → ι) (hg : ∀ j, Set.InjOn Sigma.fst (fiber g j)) :
    ∃ b : α → ι, (∀ j, (fiber b j).encard = M.eRank) ∧
      (∀ x y, b x = b y → c x = c y → x = y) ∧
      (∀ j, point '' (fiber g j) ⊆ fiber b j) := by
  classical
  let a (i : ι) (x : B i) : fiber c i := ⟨x,hB i x.property⟩
  have h (i : ι) : ∃ d : (fiber c i) ≃ ι, ∀ x : B i, d (a i x) = g ⟨i,x⟩ := by
    apply complete_row
    · have he := (hc i).encard_eq_eRank.trans hr
      rw [Set.encard_eq_coe_toFinset_card,Set.toFinset_card] at he
      exact_mod_cast he
    · exact fun _ _ he => Subtype.ext (congrArg (fun u : fiber c i => u.val) he)
    · intro x y he
      have he' : (⟨i,x⟩ : Labels B) = ⟨i,y⟩ :=
        hg (g ⟨i,y⟩) (show ⟨i,x⟩ ∈ fiber g (g ⟨i,y⟩) from he)
          (show ⟨i,y⟩ ∈ fiber g (g ⟨i,y⟩) from rfl) rfl
      exact eq_of_heq (Sigma.mk.inj_iff.mp he').2
  choose d hd using h
  let b (x : α) := d (c x) ⟨x,rfl⟩
  have bp (i : ι) (x : fiber c i) : b x = d i x := by
    obtain ⟨x,hx⟩ := x
    change c x = i at hx
    subst i
    rfl
  have hin (x y : α) (he : b x = b y) (hf : c x = c y) : x = y := by
    let z : fiber c (c y) := ⟨x,hf⟩
    have hh : d (c y) z = d (c y) ⟨y,rfl⟩ := (bp _ z).symm.trans he
    exact congrArg Subtype.val ((d (c y)).injective hh)
  refine ⟨b,?_,hin,?_⟩
  · intro j
    have hb : Function.Bijective (fun x : fiber b j => c x) := by
      constructor
      · intro x y e
        exact Subtype.ext (hin x y ((show b x = j from x.property).trans
          (show b y = j from y.property).symm) e)
      · intro i
        let x := (d i).symm j
        exact ⟨⟨x,(bp i x).trans ((d i).apply_symm_apply j)⟩,x.property⟩
    rw [Set.encard_eq_coe_toFinset_card,Set.toFinset_card,
      Fintype.card_congr (Equiv.ofBijective _ hb),hr]
  · rintro j _ ⟨⟨i,x⟩,hx,rfl⟩
    exact (bp i (a i x)).trans ((hd i x).trans hx)

theorem lift_packing (hc : ∀ i, M.IsBase (fiber c i)) (hr : M.eRank = Fintype.card ι)
    (Q : Matroid α) (q : ℕ) (hq : Q.eRank = q) (hw : 4*q ≤ Fintype.card ι + 3)
    (rows : ∀ i, ∃ S, Q.IsBase S ∧ S ⊆ fiber c i)
    (cols : ∀ X : Set α, X.encard = M.eRank → Set.InjOn c X →
      (∃ S, Q.IsBase S ∧ S ⊆ X) → M.IsBase X) : RainbowPacking M c := by
  choose B hb hs using rows
  obtain ⟨g,hg,_,hd⟩ := width Q B hb q hq hw
  obtain ⟨b,hk,hin,he⟩ := extend_columns hc hr hs g hg
  refine ⟨b,fun j => cols _ (hk j) ?_ ⟨_,hd j,he j⟩,hin⟩
  intro x hx y hy h
  exact hin _ _ ((show b x = j from hx).trans (show b y = j from hy).symm) h

end Rota

namespace Rota
open Matroid

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}

/-- The possible obstructions are the closures of dependent rainbow
transversals. Contracting an arbitrary subset common to them all suffices
whenever the remaining rank is small enough. -/
theorem common_contraction (hc : ∀ i, M.IsBase (fiber c i))
    (hr : M.eRank = Fintype.card ι) {P : Set α} (hp : P ⊆ M.E) (q : ℕ)
    (hq : (M.contract P).eRank = q) (hw : 4*q ≤ Fintype.card ι + 3)
    (hP : ∀ X : Set α, X.encard = M.eRank → Set.InjOn c X →
      M.Dep X → P ⊆ M.closure X) : RainbowPacking M c := by
  apply lift_packing hc hr (M.contract P) q hq hw
  · intro i
    obtain ⟨S,hs,hx⟩ := ((hc i).spanning.contract P).exists_isBase_subset
    exact ⟨S,hs,hx.trans Set.diff_subset⟩
  · rintro X hx hi ⟨S,hs,hsub⟩
    by_cases hX : M.Indep X
    · exact hX.isBase_of_eRk_ge (Set.toFinite X) (hX.eRk_eq_encard.trans hx).symm.le
    have hE : X ⊆ M.E := fun x _ => all_ground hc x
    have hPX := hP X hx hi (Matroid.dep_iff.mpr ⟨hX,hE⟩)
    have hspan := ((Matroid.contract_spanning_iff hp).mp hs.spanning).1
    obtain ⟨D,hD,hD'⟩ := hspan.exists_isBase_subset
    exact span_contains_base hD
      (hD'.trans (Set.union_subset (hsub.trans (M.subset_closure X hE)) hPX)) hx

/-- In particular one may intersect the spans of all rainbow circuits. -/
theorem common_circuit_span (hc : ∀ i, M.IsBase (fiber c i))
    (hr : M.eRank = Fintype.card ι) {P : Set α} (hp : P ⊆ M.E) (q : ℕ)
    (hq : (M.contract P).eRank = q) (hw : 4*q ≤ Fintype.card ι + 3)
    (hP : ∀ C : Set α, M.IsCircuit C → Set.InjOn c C → P ⊆ M.closure C) :
    RainbowPacking M c := by
  apply common_contraction hc hr hp q hq hw
  intro X _ hi hd
  obtain ⟨C,hc',hs⟩ := hd.exists_isCircuit_subset
  exact (hP _ hs (hi.mono hc')).trans (M.closure_mono hc')

end Rota
