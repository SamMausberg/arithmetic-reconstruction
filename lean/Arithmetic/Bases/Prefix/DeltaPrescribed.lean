import Arithmetic.Bases.Prefix.DeltaGaps

/-! # Completing a prescribed arrangement with two arbitrary bases

Fix the first n−2 rows as permutations of the same basis. Provided there
are no repeated entries in any column, the last two arbitrary bases can
be placed without changing a single prescribed entry. The second theorem
allows different original labels spanning the prescribed columns, for
example parallel copies of the same basis elements.
-/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α ι κ : Type*} [Finite ι] [Finite κ] {B X Y : Set α}
  {P A : κ → ι → α} {M : Matroid α}

lemma two_omissions (hn : Nat.card κ + 2 = Nat.card ι)
    (hp : ∀ i, BijOn (P i) univ B) (hi : ∀ j, Injective (fun i ↦ P i j))
    (b : α) (hb : b ∈ B) :
    {j | b ∉ range (fun i ↦ P i j)}.ncard = 2 := by
  have hh (i : κ) : ∃ j, P i j = b := by
    obtain ⟨j,_,hj⟩ := (hp i).surjOn hb
    exact ⟨j,hj⟩
  choose g hg using hh
  have hinj : Injective g := by
    intro i k he
    apply hi (g i)
    exact (hg i).trans (by rw [he]; exact (hg k).symm)
  have he : {j | b ∉ range (fun i ↦ P i j)} = (range g)ᶜ := by
    ext j
    simp only [mem_setOf_eq,mem_compl_iff]
    apply not_congr
    constructor
    · rintro ⟨i,hij⟩
      exact ⟨i,(hp i).injOn (mem_univ _) (mem_univ _) ((hg i).trans hij.symm)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,hg i⟩
  have hc := ncard_add_ncard_compl (range g)
  rw [ncard_range_of_injective hinj] at hc
  rw [he]
  omega

/-- Every prescribed row permutation of n−2 identical bases, with
    independent columns, extends to a full Rota arrangement. -/
theorem prescribed (hn : Nat.card κ + 2 = Nat.card ι) (hr : M.eRank = ↑(Nat.card ι))
    (hB : M.IsBase B) (hX : M.IsBase X) (hY : M.IsBase Y)
    (hp : ∀ i, BijOn (P i) univ B) (hi : ∀ j, Injective (fun i ↦ P i j)) :
    ∃ x y : ι → α, BijOn x univ X ∧ BijOn y univ Y ∧
      ∀ j, M.IsBase (range (fun i ↦ P i j) ∪ {x j,y j}) := by
  apply prescribed_gaps (by omega) hr hB hX hY _ _ (two_omissions hn hp hi)
  · intro j
    exact range_subset_iff.mpr (fun i ↦ (hp i).mapsTo (mem_univ j))
  · intro j
    rw [ncard_range_of_injective (hi j),hn]

lemma basis_of_closure {n : ℕ} (hr : M.eRank = ↑n) (hX : M.IsBase X)
    (hf : Y.Finite) (hc : Y.ncard ≤ n) (hs : X ⊆ M.closure Y) : M.IsBase Y := by
  have he := M.eRk_mono hs
  rw [hX.eRk_eq_eRank,M.eRk_closure_eq] at he
  have hle : Y.encard ≤ M.eRank := by rw [hr,← hf.cast_ncard_eq]; exact ENat.coe_le_coe.mpr hc
  have hi : M.Indep Y :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite hf).mpr
      ((M.eRk_le_encard Y).antisymm (hle.trans he))
  exact hi.isBase_of_eRk_ge hf he

/-- More generally the prescribed columns may have arbitrary labels
    spanning the indicated columns of the repeated basis arrangement. -/
theorem prescribed_spans (hn : Nat.card κ + 2 = Nat.card ι) (hr : M.eRank = ↑(Nat.card ι))
    (hB : M.IsBase B) (hX : M.IsBase X) (hY : M.IsBase Y)
    (hp : ∀ i, BijOn (P i) univ B) (hi : ∀ j, Injective (fun i ↦ P i j))
    (ha : ∀ j, range (fun i ↦ P i j) ⊆ M.closure (range (fun i ↦ A i j))) :
    ∃ x y : ι → α, BijOn x univ X ∧ BijOn y univ Y ∧
      ∀ j, M.IsBase (range (fun i ↦ A i j) ∪ {x j,y j}) := by
  obtain ⟨x,y,hx,hy,hh⟩ := prescribed hn hr hB hX hY hp hi
  refine ⟨x,y,hx,hy,fun j ↦ basis_of_closure hr (hh j) ?_ ?_ ?_⟩
  · exact (finite_range _).union ((Set.finite_singleton _).insert _)
  · apply le_trans (ncard_union_le _ _)
    have h₁ := Finite.card_range_le (fun i ↦ A i j)
    rw [Nat.card_coe_set_eq] at h₁
    have h₂ := ncard_insert_le (x j) {y j}
    rw [ncard_singleton] at h₂
    omega
  · have hs : {x j,y j} ⊆ M.E := subset_union_right.trans (hh j).subset_ground
    exact union_subset ((ha _).trans (M.closure_mono subset_union_left))
      ((M.subset_closure _ hs).trans (M.closure_mono subset_union_right))

end Rota.Delta
