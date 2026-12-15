import Arithmetic.Bases.Types.RotaRepeatOrdered
import Arithmetic.Bases.Types.RotaRepeatRows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Four repeated basis types

For rank a multiple of four, the conjecture holds for arbitrary
multiplicities up to half the rank. The ground set may be infinite and
the four bases may have any overlaps.
-/
noncomputable section
open scoped Classical

namespace Rota
namespace Repeat
open Binary Finset

variable {α ι : Type*} [Fintype ι] {M : Matroid α} {B : ι → Set α} {n k : ℕ}

lemma encode [Nonempty ι] (hr : M.eRank = n) (hb : ∀ i, M.IsBase (B i))
    (ht : (Set.range B).ncard ≤ 4) (hc : ∀ X, {i | B i = X}.ncard ≤ k) :
    ∃ (U : Fin 4 → Finset α) (r : ι → Fin 4),
      (∀ i, B i = ↑(U (r i))) ∧ (∀ j, Basis (ofMatroid M) n (U j)) ∧
      ∀ j, number r j ≤ k := by
  letI := (Set.finite_range B).fintype
  letI : Nonempty ↥(Set.range B) := ⟨Set.rangeFactorization B (Classical.arbitrary ι)⟩
  have hc' : Fintype.card ↥(Set.range B) ≤ Fintype.card (Fin 4) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_fin]
    exact ht
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc'
  let r := f ∘ Set.rangeFactorization B
  let V (j : Fin 4) := (Function.invFun f j).val
  have he (i : ι) : B i = V (r i) := by
    unfold V r
    rw [Function.comp_apply, Function.leftInverse_invFun f.injective]
    rfl
  have hv (j : Fin 4) : M.IsBase (V j) := by
    obtain ⟨i,hi⟩ := (Function.invFun f j).property
    rw [← show B i = V j from hi]
    exact hb i
  have hv' (j : Fin 4) : (V j).encard = n := (hv j).encard_eq_eRank.trans hr
  let U (j : Fin 4) := (Set.finite_of_encard_eq_coe (hv' j)).toFinset
  have hu (j : Fin 4) : ↑(U j) = V j := Set.Finite.coe_toFinset _
  refine ⟨U,r,fun i ↦ (he i).trans (hu _).symm,?_,?_⟩
  · intro j
    have hh : (U j).card = n := by
      have hf := hv' j
      rw [← hu, Set.encard_coe_eq_coe_finsetCard] at hf
      exact_mod_cast hf
    refine ⟨hh,?_⟩
    rw [← hh,← ofMatroid_indep,hu]
    exact (hv j).indep
  · intro j
    rw [number_eq]
    refine le_trans (Set.ncard_le_ncard ?_) (hc (V j))
    intro i hi
    exact (he i).trans (congrArg V hi)

lemma decode {U : Fin 4 → Finset α} {r : ι → Fin 4}
    (hn : Fintype.card ι = n) (hr : M.eRank = Fintype.card ι)
    (hB : ∀ i, B i = ↑(U (r i)))
    (h : Four (ofMatroid M) n (U 0) (U 1) (U 2) (U 3)
      (number r 0) (number r 1) (number r 2) (number r 3)) :
    Rearrangement M B := by
  obtain ⟨X,Y,Z,W,hx,hy,hz,hw,hfull⟩ := h
  let e : ι ≃ Fin n := Fintype.equivOfCardEq (by simp [hn])
  let V (k : Fin 4) := if k = 0 then X ∘ e else if k = 1 then Y ∘ e
    else if k = 2 then Z ∘ e else W ∘ e
  have hv (k : Fin 4) : Profile (U k) (V k) (number r k) (number r k) := by
    fin_cases k
    · exact hx.reindex e
    · exact hy.reindex e
    · exact hz.reindex e
    · exact hw.reindex e
  apply realize hr hB hv
  intro j
  have he : (⋃ k, (↑(V k j) : Set α)) = ↑(X (e j) ∪ Y (e j) ∪ Z (e j) ∪ W (e j)) := by
    ext x
    simp only [Set.mem_iUnion, mem_coe,mem_union]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl (Or.inl (Or.inl hi))
      · exact Or.inl (Or.inl (Or.inr hi))
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro (((hx|hy)|hz)|hw)
      · exact ⟨0,hx⟩
      · exact ⟨1,hy⟩
      · exact ⟨2,hz⟩
      · exact ⟨3,hw⟩
  rw [he,← ofMatroid_coe,hfull,hn]

end Repeat

open Repeat Binary in
/-- Four or fewer distinct input bases, each supplied at most half the time. -/
theorem repeated_quarters {α ι : Type*} [Fintype ι] (M : Matroid α) (B : ι → Set α)
    (m : ℕ) (hm : 2 ≤ m) (hn : Fintype.card ι = 4*m)
    (hr : M.eRank = Fintype.card ι) (hb : ∀ i, M.IsBase (B i))
    (htypes : (Set.range B).ncard ≤ 4) (hcount : ∀ X, {i | B i = X}.ncard ≤ 2*m) :
    Rearrangement M B := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hr' : M.eRank = (4*m : ℕ) := by rw [hr, hn]
  obtain ⟨U,r,he,hu,hc⟩ := encode hr' hb htypes hcount
  have hf := sum_number r
  rw [Fin.sum_univ_four,hn] at hf
  have bd : Bound (ofMatroid M) (4*m) := ⟨ofMatroid_cap M, ofMatroid_upper hr'⟩
  exact decode hn hr he (four_quarters hm hf (hc _) (hc _) (hc _) (hc _)
    bd (hu _) (hu _) (hu _) (hu _))

end Rota
