import Arithmetic.Bases.LabelledGirth.RotaGirthPowerDef

/-!
# Private coordinates and simultaneous deletion

A set of private witnesses bounds a rank difference. When the witnesses are
coloops of a column, deleting all of them realizes the intersection of the
corresponding coordinate closures inside the column span.
-/
noncomputable section
namespace Rota.Girth.Pivot

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {F G : Set α}
    {x : ι → α} {T : Set ι}

private lemma rank_with_witnesses (hM : M.E = Set.univ)
    (hp : ∀ i ∈ T, x i ∉ M.closure (G ∪ x '' (T \ {i}))) :
    rk M (G ∪ x '' T) = rk M G + T.ncard := by
  induction T, Set.toFinite T using Set.Finite.induction_on with
  | empty => simp
  | @insert i S hi _ ih =>
    have hs : ∀ k ∈ S, x k ∉ M.closure (G ∪ x '' (S \ {k})) := by
      intro k hk hc
      apply hp k (Set.mem_insert_of_mem _ hk)
      exact M.closure_mono (Set.union_subset_union_right _
        (Set.image_mono (Set.diff_subset_diff_left (Set.subset_insert _ _)))) hc
    have he : x i ∉ M.closure (G ∪ x '' S) := by
      simpa [hi] using hp i (Set.mem_insert _ _)
    rw [Set.image_insert_eq, Set.union_insert,
      rk_insert_of_notMem (show x i ∈ M.E \ M.closure (G ∪ x '' S) from
        ⟨by simp [hM], he⟩), ih hs, Set.ncard_insert_of_notMem hi, Nat.add_assoc]

lemma private_rank (hM : M.E = Set.univ) (hGF : G ⊆ F) (hxF : ∀ i ∈ T, x i ∈ F)
    (hp : ∀ i ∈ T, x i ∉ M.closure (G ∪ x '' (T \ {i}))) : rk M G + T.ncard ≤ rk M F := by
  rw [← rank_with_witnesses hM hp]
  exact rk_mono M (Set.union_subset hGF (Set.image_subset_iff.mpr hxF))

omit [Fintype α] in
lemma trim_mem (hM : M.E = Set.univ) (hi : Function.Injective x)
    (ht : ∀ i ∈ T, x i ∉ M.closure (Set.range x \ {x i}))
    {y : α} (hy : y ∈ M.closure (Set.range x))
    (hc : ∀ i ∈ T, y ∈ M.closure (Set.range x \ {x i})) :
    y ∈ M.closure (x '' Tᶜ) := by
  induction T, Set.toFinite T using Set.Finite.induction_on with
  | empty => simpa using hy
  | @insert i S _ _ ih =>
    have hys := ih (fun k hk ↦ ht k (Set.mem_insert_of_mem _ hk))
      (fun k hk ↦ hc k (Set.mem_insert_of_mem _ hk))
    let U := x '' (insert i S)ᶜ
    let R := Set.range x \ {x i}
    have hsub : x '' Sᶜ ⊆ insert (x i) U := by
      rintro _ ⟨k,hk,rfl⟩
      by_cases he : k = i
      · exact Or.inl (congrArg x he)
      exact Or.inr ⟨k,fun h ↦ h.elim he hk,rfl⟩
    have hUR : U ⊆ R := by
      rintro _ ⟨k,hk,rfl⟩
      exact ⟨Set.mem_range_self _, fun h ↦ hk (Or.inl (hi h))⟩
    by_contra hn
    have he := Matroid.closure_exchange
      (show y ∈ M.closure (insert (x i) U) \ M.closure U from ⟨M.closure_mono hsub hys, hn⟩)
    have hu : insert y U ⊆ M.closure R :=
      Set.insert_subset (hc i (Set.mem_insert _ _))
        (hUR.trans (M.subset_closure _ (by simp [hM])))
    exact ht i (Set.mem_insert _ _) (by simpa using M.closure_mono hu he.1)

end Rota.Girth.Pivot
