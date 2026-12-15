import Arithmetic.Bases.Prefix.DeltaLocal

/-! Choose the first coordinate of a size-three block in advance.
    A label missing a support is assigned by symmetric exchange. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {R : Rank α} {B A D Z P Q : Set α}
  {x y i j a b c : α} {f g : α → α}

/-- A leading coordinate that admits both required tests for every
    choice of the first coordinate d of the second block. -/
def First (R : Rank α) (B A P : Set α) (a : α) : Prop :=
  a ∈ A ∧ ∀ d ∈ B, ∃ (f : α → α) (b c : α),
    Local R B A P f ∧ A \ {a} = {b,c} ∧ b ≠ c ∧
    R.Good B f a b c ∧ R.Good B f b c d

lemma Local.add (ha : a ∈ A) (hx : x ∈ P) (hxa : R.Hits B x a)
    (hf : Local R B (A \ {a}) (P \ {x}) f) :
    ∃ g, Local R B A P g ∧ g a = x ∧ ∀ i ∈ A \ {a}, g i = f i := by
  have hsing : BijOn (fun _ ↦ x) {a} {x} := by
    refine ⟨by simp [MapsTo],?_,?_⟩
    · exact injOn_singleton _ _
    · simp [SurjOn]
  obtain ⟨g,hg,hA,hD⟩ := join_bijOn disjoint_sdiff_right disjoint_sdiff_right hsing hf.1
  rw [union_diff_cancel (singleton_subset_iff.mpr ha),
    union_diff_cancel (singleton_subset_iff.mpr hx)] at hg
  have he := hA a (mem_singleton _)
  refine ⟨g,⟨hg,?_⟩,he,hD⟩
  intro i hi
  by_cases h : i = a
  · rw [h,he]; exact hxa
  have hi' : i ∈ A \ {a} := ⟨hi,h⟩
  rw [hD i hi']; exact hf.2 i hi'

variable [Finite α]

lemma Rank.first_sparse (hB : R.Base B) (ha : A ⊆ B)
    (hp : (R.over (B \ A)).Base P) (hn : A.ncard = 3)
    (hx : x ∈ P) (hi : i ∈ A) (hxi : ¬ R.Hits B x i) :
    ∃ a, First R B A P a := by
  letI : Nonempty α := ⟨x⟩
  obtain ⟨a,ha',hxa,hp'⟩ := exchange_block hB ha hp hx
  have hia : i ≠ a := fun h ↦ hxi (h.symm ▸ hxa)
  have hsub : A \ {a} ⊆ B := diff_subset.trans ha
  have hh := ncard_diff_singleton_add_one ha'
  have hc : (A \ {a}).ncard = 2 := by omega
  obtain ⟨f,hf⟩ := match_block hB hsub hp'
  obtain ⟨g,hg,hga,hgf⟩ := hf.add ha' hx hxa
  refine ⟨a,ha',?_⟩
  intro d hd
  obtain ⟨b,c,hbc,hne,hg'⟩ := hf.choose_pair hB hsub hp' hc hd
  have hb := hbc.symm.subset (mem_insert _ _)
  have hc' := hbc.symm.subset (mem_insert_of_mem _ (mem_singleton _))
  refine ⟨g,b,c,hg,hbc,hne,?_,?_⟩
  · intro he
    have hii := hbc.subset (show i ∈ A \ {a} from ⟨hi,hia⟩)
    apply hxi
    rw [← hga]
    rcases mem_insert_iff.mp hii with rfl | hic
    · exact he.1
    · rw [mem_singleton_iff.mp hic]; exact he.2.1
  · rw [Good,hgf _ hb,hgf _ hc']
    exact hg'

end Rota.Delta
