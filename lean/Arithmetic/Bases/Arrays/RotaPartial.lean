import Arithmetic.Bases.Arrays.RotaPartialCount
import Mathlib.Data.Fintype.Sigma

/-!
# Partial rainbow rearrangements

In a family of m bases, choose any designated set of rank at most r.
When 4r ≤ m+3, the labelled occurrences can be rearranged into m bases
such that the designated entries in any output have distinct source rows.
There is no condition on the rank of the full matroid except finiteness.
-/
noncomputable section
open scoped Classical
namespace Rota
namespace Partial
open Matroid Finset Path

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {M : Matroid α} {T : Set α} {c b : α → ι} {f : α} {r : ℕ}

lemma complete {R : Finset α} {d : α → ℕ} {P U : ι ⊕ α → Finset (ι ⊕ α)}
    (S : Search (tag T c) (name b) f (circuitStep M (name b) f) R d P U)
    (C : Credit M T b f R U) (hc : ∀ i, M.IsBase (fiber c i))
    (hb : ∀ i, M.IsBase (fiber b i)) (hr : M.eRk T ≤ r)
    (hw : 4*r ≤ Fintype.card ι + 3)
    (hdup : ∃ y, y ≠ f ∧ name b y = name b f ∧ tag T c y = tag T c f) :
    ∃ (σ : Equiv.Perm α) (d : α → ℕ), Improvement (tag T c) (name b) f
      (circuitStep M (name b) f) (circuitEnd M (name b) f) σ d := by
  obtain ⟨x,j,hx,hout,hfree,hp⟩ := usable S.ledger C S.root hc hb hr hw
  obtain ⟨σ,e,w,v⟩ := S.reach x hx
  have hnew : Sum.inl j ∉ e (tag T c x) := fun hj ↦ hp (v.ended hj)
  by_cases hcl : x ∈ M.closure (shortCol b f j)
  · have hm : x ∉ shortCol b f j := fun h ↦
      hout (M.subset_closure _ (fun z _ ↦ all_ground hb z) (mem_filter.mpr ⟨hx,h⟩))
    obtain ⟨y,hy,hcy,hys⟩ := find_outside_circuit (shortCol_indep hb f j) hcl hm hout
    have hyr : y ∉ R := fun h ↦ hys (mem_filter.mpr ⟨h, hy⟩)
    have hstep : circuitStep M b f x y := by
      unfold circuitStep
      rw [hy.2]
      exact ⟨hcl,hm,hcy⟩
    obtain ⟨R',d',P',hlt,hRS,hmarked,S'⟩ := S.grow_with_children hx w v hfree hnew
      ⟨y,hyr,hy.1,name_eq.mpr hy.2,step_name.mpr hstep⟩
    have C' := C.advance (c := c) hb hRS hout ⟨y,hyr,hy.1,hy.2,hstep⟩ hmarked
    exact complete S' C' hc hb hr hw hdup
  · have hj : j = b f := by
      by_contra hn
      rw [shortCol_eq_of_ne hn, (hb j).closure_eq] at hcl
      exact hcl (all_ground hb x)
    subst j
    exact ⟨σ,d,w.finish hdup hfree hnew (end_name.mpr hcl)⟩
termination_by Fintype.card α - R.card
decreasing_by
  have := R'.card_le_univ
  omega

end Partial
open Matroid Finset

def PartialPacking {α ι : Type*} (M : Matroid α) (c : α → ι) (T : Set α) : Prop :=
  ∃ b : α → ι, (∀ j, M.IsBase (fiber b j)) ∧
    ∀ x ∈ T, ∀ y ∈ T, b x = b y → c x = c y → x = y

/-- Designated occurrences may be chosen individually. -/
theorem partial_labelled {α ι : Type*} [Fintype α] [Fintype ι]
    (M : Matroid α) (c : α → ι) (hc : ∀ i, M.IsBase (fiber c i))
    (T : Set α) (r : ℕ) (hr : M.eRk T ≤ r) (hw : 4*r ≤ Fintype.card ι + 3) :
    PartialPacking M c T := by
  let good := univ.filter (fun b : α → ι ↦ ∀ j, M.IsBase (fiber b j))
  have hg : good.Nonempty := ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
  let value (b : α → ι) := score (Partial.tag T c) (Partial.name b)
  obtain ⟨b, hbg, hmax⟩ := good.exists_max_image value hg
  have hb := (mem_filter.mp hbg).2
  refine ⟨b,hb,?_⟩
  intro x hx y hy he hcol
  by_contra hne
  have hdup : ∃ z, z ≠ x ∧ Partial.name b z = Partial.name b x ∧
      Partial.tag T c z = Partial.tag T c x :=
    ⟨y,Ne.symm hne,congrArg Sum.inl he.symm,by simp [Partial.tag,hx,hy,hcol]⟩
  obtain ⟨σ,d,h⟩ := Partial.complete (Path.initial _ _ _ _) (Partial.credit_empty M T b x)
    hc hb hr hw hdup
  have hbase (j : ι) : M.IsBase (fiber (b ∘ σ) j) := by
    have hj : M.IsBase (fiber (Partial.name b) (.inl j)) := by simpa using hb j
    have hu := improve_isBase_at (all_ground hb) h (.inl j) hj
    change M.IsBase (fiber (Partial.name (b ∘ σ)) (.inl j)) at hu
    simpa using hu
  exact h.gain.not_ge (hmax (b ∘ σ) (mem_filter.mpr ⟨mem_univ _,hbase⟩))

/-- For a family of bases the designation can be made by physical point,
with arbitrary repetitions across input bases. -/
theorem partial_rearrangement {β ι : Type*} [Fintype ι] (M : Matroid β)
    (B : ι → Set β) (hB : ∀ i, M.IsBase (B i)) (hfin : M.eRank ≠ ⊤)
    (T : Set β) (r : ℕ) (hr : M.eRk T ≤ r) (hw : 4*r ≤ Fintype.card ι + 3) :
    ∃ b : Labels B → ι,
      (∀ j, Set.InjOn Sigma.fst (fiber b j ∩ point ⁻¹' T)) ∧
      (∀ j, Set.InjOn point (fiber b j)) ∧ (∀ j, M.IsBase (point '' fiber b j)) := by
  letI : ∀ i, Fintype (B i) := fun i ↦
    (Set.finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans
      (ENat.coe_toNat hfin).symm)).fintype
  have hu : (M.comap (point (B := B))).eRk (point ⁻¹' T) ≤ r := by
    rw [M.eRk_comap]
    exact (M.eRk_mono (Set.image_preimage_subset _ _)).trans hr
  obtain ⟨b,hb,hc⟩ := partial_labelled _ _ (lift_rows hB) _ r hu hw
  refine ⟨b,?_,fun j ↦ (Matroid.comap_isBase_iff.mp (hb j)).2.1,?_⟩
  · intro j x hx y hy hxy
    exact hc x hx.2 y hy.2 ((show b x = j from hx.1).trans (show b y = j from hy.1).symm) hxy
  · intro j
    apply (Matroid.comap_isBase_iff.mp (hb j)).1.isBase_of_isBase_subset (hB j)
    rw [← row_image B j]
    exact Set.image_mono (fun x _ ↦ (hB x.1).subset_ground x.2.2)

end Rota
