import Arithmetic.Bases.Types.RotaSageTree

/-!
# A certificate implies the original row rearrangement

Each batch uses one arbitrary basis, with any overlap between batches.
The certificate involves only the distinguished first basis and colour
frequencies. Its terminal columns must have width one.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Sage
open Binary Repeat

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {M : Matroid α} {B : ι → Set α} {A : κ → Finset α} {r : ι → κ} {k : κ}
    {L : Level α}

/-- Any certificate of unit terminal widths proves Rota's conclusion. -/
theorem Certificate.rearrange
    (h : Certificate (A k) (number r) (univ.erase k) L) (hw : ∀ j, L.width j = 1)
    (hr : M.eRank = Fintype.card ι) (hA : ∀ i, M.IsBase ↑(A i))
    (hB : ∀ i, B i = ↑(A (r i))) : Rearrangement M B := by
  have bd : Bound (ofMatroid M) (Fintype.card ι) := ⟨ofMatroid_cap M, ofMatroid_upper hr⟩
  have hb (i : κ) : Basis (ofMatroid M) (Fintype.card ι) (A i) := by
    have hsize := (hA i).encard_eq_eRank.trans hr
    rw [Set.encard_coe_eq_coe_finsetCard] at hsize
    have hsize' : (A i).card = Fintype.card ι := by exact_mod_cast hsize
    exact ⟨hsize',(ofMatroid_indep.mp (hA i).indep).trans hsize'⟩
  obtain ⟨V,hV,hfull⟩ := h.placed bd (hb k) hb
  have hg := h.good
  have hcol : Fintype.card L.Col = Fintype.card ι := by
    simpa only [hw,sum_const,card_univ,smul_eq_mul,mul_one] using hg.size.trans (hb k).size
  let e : ι ≃ L.Col := Fintype.equivOfCardEq hcol.symm
  let U (i : κ) := if i = k then L.items else V i
  have hp (i : κ) : Profile (A i) (U i) (number r i) (number r i) := by
    by_cases hi : i = k
    · subst i
      have ht := sum_erase_add univ (number r) (mem_univ k)
      rw [sum_number] at ht
      simp only [U,↓reduceIte]
      refine ⟨hg.sub,?_,?_⟩
      · intro j
        have hf := hg.fill j
        rw [hw,one_mul,(hb k).size] at hf
        omega
      · intro x hx
        have hc := hg.count x hx
        omega
    · have hv := hV i (mem_erase.mpr ⟨hi,mem_univ _⟩)
      simp only [U,hi,↓reduceIte]
      exact ⟨hv.sub,fun j ↦ by simpa only [hw, one_mul] using hv.size j,hv.count⟩
  apply realize hr hB (fun i ↦ (hp i).reindex e)
  intro j
  have he : (⋃ i, (↑((U i ∘ e) j) : Set α)) =
      ↑(L.items (e j) ∪ (univ.erase k).biUnion (fun i ↦ V i (e j))) := by
    ext x
    simp only [Set.mem_iUnion,Function.comp_apply,mem_coe,mem_union,mem_biUnion,
      mem_erase,mem_univ,and_true]
    constructor
    · rintro ⟨i,hi⟩
      by_cases hi' : i = k
      · exact Or.inl (by simpa only [U,hi',↓reduceIte] using hi)
      · exact Or.inr ⟨i,hi',by simpa only [U,hi',↓reduceIte] using hi⟩
    · rintro (hx | ⟨i,hi,hx⟩)
      · exact ⟨k,by simpa only [U,↓reduceIte]⟩
      · exact ⟨i,by simpa only [U,hi,↓reduceIte]⟩
  rw [he,←ofMatroid_coe,hfull]

end Rota.Sage
