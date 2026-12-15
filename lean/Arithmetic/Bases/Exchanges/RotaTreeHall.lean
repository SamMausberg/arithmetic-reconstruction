import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-! # Equal quotas in a finite marriage problem -/
noncomputable section
namespace Rota.Girth.Pivot
open Set
open scoped Classical

theorem quota {β γ : Type*} [Finite β] [Fintype γ]
    (V : Set β) (R : β → Set γ) (t : ℕ)
    (h : ∀ K ⊆ V, t * K.ncard ≤ {x | ∃ i ∈ K, x ∈ R i}.ncard) :
    ∃ L : β → Set γ, (∀ i ∈ V, (L i).ncard = t ∧ L i ⊆ R i) ∧
      ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Disjoint (L i) (L j) := by
  let A := V × Fin t
  letI : Fintype V := Fintype.ofFinite _
  letI : Fintype A := inferInstanceAs (Fintype (V × Fin t))
  let U (a : A) := (R a.1).toFinset
  have hu (I : Finset A) : I.card ≤ (I.biUnion U).card := by
    let C := I.image Prod.fst
    let K : Set β := Subtype.val '' (↑C : Set V)
    have hK : K ⊆ V := by rintro _ ⟨i,_,rfl⟩; exact i.property
    have hcard : K.ncard = C.card := by
      rw [show K = _ from rfl, Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_coe_finset]
    have hI : I ⊆ C ×ˢ (Finset.univ : Finset (Fin t)) :=
      fun a ha => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩
    apply (Finset.card_le_card hI).trans
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,← hcard,Nat.mul_comm]
    apply (h K hK).trans
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_
    rintro x ⟨_,⟨i,hi,rfl⟩,hx⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_biUnion.mpr ⟨a,ha,Set.mem_toFinset.mpr hx⟩
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' U).mp hu
  let L (i : β) : Set γ := if hi : i ∈ V then Set.range (fun a : Fin t => f (⟨i,hi⟩,a)) else ∅
  refine ⟨L,fun i hi => ?_,fun i hi j hj hij => ?_⟩
  · rw [show L i = _ from dif_pos hi]
    refine ⟨?_, Set.range_subset_iff.mpr (fun a => Set.mem_toFinset.mp (hm (⟨i,hi⟩,a)))⟩
    rw [Set.ncard_range_of_injective
      (fun a b hab => congrArg Prod.snd (hf hab)),Nat.card_eq_fintype_card,Fintype.card_fin]
  rw [show L i = _ from dif_pos hi, show L j = _ from dif_pos hj]
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,he⟩
  exact hij (congrArg (fun u : A => u.1.val) (hf he.symm))

end Rota.Girth.Pivot
