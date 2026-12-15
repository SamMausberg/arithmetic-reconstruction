import Arithmetic.Bases.LabelledGirth.RotaGirthPlantDef

/-!
# Simultaneous choice of flats and quotient bases

Order feasible families of flats by pointwise inclusion. If the spread estimate
fails at one block, shrink its flat and extend all its row bases in the new
contraction. No other block loses any of its ignored labels.
-/
open scoped Classical

noncomputable section
namespace Rota.Girth.Seed

variable {α ι : Type*} {M : Matroid α} {n d p : ℕ}

/-- A basis in a contraction can be enlarged within its row when the contracted
set shrinks. -/
theorem extend {A D F G : Set α} (hA : M.IsBase A)
    (hGF : G ⊆ F) (hD : D ⊆ A) (hb : (M.contract F).IsBase D) :
    ∃ D', D ⊆ D' ∧ D' ⊆ A ∧ (M.contract G).IsBase D' := by
  have hind : (M.contract G).Indep D := by
    apply Matroid.Indep.of_contract (C := F)
    rw [Matroid.contract_contract, Set.union_eq_self_of_subset_left hGF]
    exact hb.indep
  have hsp := hA.spanning.contract G
  have hsub : D ⊆ A \ G := fun _ hx ↦ ⟨hD hx, (hind.subset_ground hx).2⟩
  obtain ⟨D', hd', hDD'⟩ := hind.subset_isBasis_of_subset hsub hsp.subset_ground
  exact ⟨D', hDD', hd'.subset.trans Set.diff_subset, hd'.isBase_of_spanning hsp⟩

/-- Size of a row basis, expressed in the same natural rank as the spread bounds. -/
theorem base_ncard {A : Set α} (hM : M.E = Set.univ)
    (hr : rk M Set.univ = n) (hA : M.IsBase A) : A.ncard = n := by
  rw [Set.ncard_def, hA.encard_eq_eRank, ← M.eRk_ground, hM]
  exact hr

/-- Rank of the quotient by a set on the full finite ground. -/
theorem quotient_rank [Fintype α] (hM : M.E = Set.univ)
    (hr : rk M Set.univ = n) (F : Set α) :
    (M.contract F).eRank = ↑(n - rk M F) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis F (by simp [hM])
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase
  have hb : (M.contract F).IsBase (B \ F) := by
    apply (hB.spanning.contract F).isBase_of_indep
    rw [hI.contract_indep_iff, hIB, Set.diff_union_inter]
    exact ⟨hB.indep, Set.disjoint_sdiff_right⟩
  have hc : I.ncard = rk M F := by rw [Set.ncard_def, hI.encard_eq_eRk]; rfl
  have he : B \ F = B \ I := by
    rw [hIB, Set.inter_comm B F, Set.diff_inter_self_eq_diff]
  have hiB : I ⊆ B := hIB ▸ Set.inter_subset_left
  rw [← hb.encard_eq_eRank, ← (Set.toFinite _).cast_ncard_eq, he,
    Set.ncard_diff hiB, hc, base_ncard hM hr hB]

private theorem empty_base (M : Matroid α) :
    (M.contract Set.univ).IsBase ∅ := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have h := hB.spanning.contract Set.univ
  rw [Set.diff_univ] at h
  exact h.isBase_of_indep (Matroid.empty_indep _)

/-- A family satisfying the upper bound before we pass to a minimal choice. -/
structure FeasibleEx (n d p : ℕ) (M : Matroid α) (c : α → ι) (φ : ι → ι)
    (R : Set α) (F D : ι → Set α) : Prop where
  common : ∀ i j, φ i = φ j → F i = F j
  closed : ∀ j, Closed M (F j)
  high : ∀ j, n - d ≤ rk M (F j)
  row : ∀ i, D i ⊆ {x | c x = i}
  base : ∀ i, (M.contract (F i)).IsBase (D i)
  outside : ∀ j, ((Set.univ \ F j) \ (ignored c φ D j ∪ R)).ncard ≤ p * (n - rk M (F j))

abbrev Feasible (n d p : ℕ) (M : Matroid α) (c : α → ι) (φ : ι → ι)
    (F D : ι → Set α) := FeasibleEx n d p M c φ ∅ F D

variable {R : Set α} {c : α → ι} {φ : ι → ι} {F D : ι → Set α}

private theorem initial (hM : M.E = Set.univ) (hr : rk M Set.univ = n) :
    FeasibleEx n d p M c φ R (fun _ ↦ Set.univ) (fun _ ↦ ∅) := by
  refine ⟨fun _ _ _ ↦ rfl, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ Set.empty_subset _,
    fun _ ↦ empty_base M, fun _ ↦ ?_⟩
  · exact show M.closure Set.univ = Set.univ by rw [← hM, M.closure_ground]
  · rw [hr]; exact Nat.sub_le _ _
  · simp

private theorem ignored_mono {D' : ι → Set α} (h : ∀ i, D i ⊆ D' i) (i j : ι)
    (hij : φ i = φ j) : ignored c φ D j ⊆ ignored c φ D' i := by
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact Or.inl (Set.mem_iUnion.mpr ⟨k, h k hk⟩)
  · exact Or.inr (show φ (c x) = φ i from Eq.trans hx hij.symm)

private theorem tighten [Fintype α] (hr : rk M Set.univ = n)
    (hrow : ∀ i, M.IsBase {x | c x = i}) (h : FeasibleEx n d p M c φ R F D)
    (j : ι) {G : Set α} (hG : G ⊆ F j) (hcl : Closed M G) (hhi : n - d ≤ rk M G)
    (hmiss : ((F j \ G) \ (ignored c φ D j ∪ R)).ncard < p * (rk M (F j) - rk M G)) :
    ∃ F' D', FeasibleEx n d p M c φ R F' D' ∧ F' ≤ F ∧ ¬ F ≤ F' := by
  let F' : ι → Set α := fun i ↦ if φ i = φ j then G else F i
  have hsub : ∀ i, F' i ⊆ F i := by
    intro i
    by_cases hij : φ i = φ j
    · simpa [F', hij, h.common i j hij] using hG
    · simp [F', hij]
  choose D' hmore hrow' hbase' using
    fun i ↦ extend (hrow i) (hsub i) (h.row i) (h.base i)
  have hstrict : ¬ F ≤ F' := by
    intro hle
    have hFG : F j ⊆ G := by simpa [F'] using hle j
    rw [Nat.sub_eq_zero_of_le (rk_mono M hFG), Nat.mul_zero] at hmiss
    omega
  refine ⟨F', D', ⟨?_, ?_, ?_, hrow', hbase', ?_⟩, hsub, hstrict⟩
  · intro i k hik
    simp only [F', hik, h.common i k hik]
  · intro i
    by_cases hij : φ i = φ j
    · simpa [F', hij] using hcl
    · simpa [F', hij] using h.closed i
  · intro i
    by_cases hij : φ i = φ j
    · simpa [F', hij] using hhi
    · simpa [F', hij] using h.high i
  · intro i
    by_cases hij : φ i = φ j
    · have hign : ignored c φ D j ∪ R ⊆ ignored c φ D' i ∪ R :=
        Set.union_subset_union_left _ (ignored_mono hmore i j hij)
      have hcover : ((Set.univ \ G) \ (ignored c φ D' i ∪ R)) ⊆
          ((Set.univ \ F j) \ (ignored c φ D j ∪ R)) ∪ ((F j \ G) \ (ignored c φ D j ∪ R)) := by
        rintro x ⟨⟨hx, hxG⟩, hxi⟩
        have hneg : x ∉ ignored c φ D j ∪ R := fun hh ↦ hxi (hign hh)
        by_cases hxF : x ∈ F j
        · exact Or.inr ⟨⟨hxF, hxG⟩, hneg⟩
        · exact Or.inl ⟨⟨hx, hxF⟩, hneg⟩
      simp only [F', if_pos hij]
      refine (Set.ncard_le_ncard hcover).trans ((Set.ncard_union_le _ _).trans ?_)
      have hle := rk_mono M (Set.subset_univ (F j))
      have hle' := rk_mono M hG
      rw [show n - rk M G = (n - rk M (F j)) + (rk M (F j) - rk M G) by omega,
        Nat.mul_add]
      exact Nat.add_le_add (h.outside j) hmiss.le
    · simp only [F', if_neg hij]
      refine le_trans ?_ (h.outside i)
      refine Set.ncard_le_ncard ?_
      intro x hx
      exact ⟨hx.1, fun hh ↦ hx.2 (hh.imp_left (fun h ↦ ignored_mono hmore i i rfl h))⟩

/-- A pointwise minimal feasible family has the required lower bound at every block. -/
theorem choiceEx [Fintype α] [Fintype ι] (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hrow : ∀ i, M.IsBase {x | c x = i}) (φ : ι → ι) (R : Set α) (d p : ℕ) :
    ∃ F D, FeasibleEx n d p M c φ R F D ∧
      ∀ j, Spread M (F j) (ignored c φ D j ∪ R) n d p := by
  let S := {F | ∃ D, FeasibleEx n d p M c φ R F D}
  have hne : S.Nonempty := ⟨fun _ ↦ Set.univ, fun _ ↦ ∅, initial hM hr⟩
  obtain ⟨F, ⟨D, h⟩, hmin⟩ := (Set.toFinite S).exists_minimal hne
  refine ⟨F, D, h, ?_⟩
  intro j G hG hcl hhi
  by_contra! hmiss
  obtain ⟨F', D', h', hsub, hnot⟩ := tighten hr hrow h j hG hcl hhi hmiss
  exact hnot (hmin (show F' ∈ S from ⟨D', h'⟩) hsub)

theorem choice [Fintype α] [Fintype ι] (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hrow : ∀ i, M.IsBase {x | c x = i}) (φ : ι → ι) (d p : ℕ) :
    ∃ F D, Feasible n d p M c φ F D ∧
      ∀ j, Spread M (F j) (ignored c φ D j) n d p := by
  simpa only [Set.union_empty] using choiceEx hM hr hrow φ ∅ d p

end Rota.Girth.Seed
