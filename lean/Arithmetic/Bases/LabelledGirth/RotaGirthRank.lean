import Arithmetic.Bases.LabelledGirth.RotaGirthDef

/-! Natural ranks of finite matroids, and strict monotonicity at a flat. -/
noncomputable section
namespace Rota.Girth

variable {α : Type*} [Fintype α] {M : Matroid α} {X Y : Set α} {e : α}

lemma rk_finite (M : Matroid α) (X : Set α) : M.eRk X ≠ ⊤ :=
  (M.isRkFinite_set X).eRk_lt_top.ne

lemma rk_mono (M : Matroid α) : Monotone (rk M) :=
  fun _ Y h ↦ ENat.toNat_le_toNat (M.eRk_mono h) (rk_finite M Y)

omit [Fintype α] in
lemma rk_closure (M : Matroid α) (X : Set α) : rk M (M.closure X) = rk M X := by
  simp only [rk, M.eRk_closure_eq]

lemma rk_insert_of_notMem (he : e ∈ M.E \ M.closure X) :
    rk M (insert e X) = rk M X + 1 := by
  rw [rk, Matroid.eRk_insert_eq_add_one he,
    ENat.toNat_add (rk_finite M X) (by simp)]
  simp [rk]

lemma rk_closure_insert_of_notMem (he : e ∈ M.E \ M.closure X) :
    rk M (M.closure (insert e X)) = rk M X + 1 := by
  rw [rk_closure, rk_insert_of_notMem he]

lemma rk_strict_of_closed (hM : M.E = Set.univ) (hX : Closed M X) (hXY : X ⊂ Y) :
    rk M X < rk M Y := by
  obtain ⟨z, hzY, hzX⟩ := Set.exists_of_ssubset hXY
  have hz : z ∈ M.E \ M.closure X := ⟨by simp [hM], by rwa [show M.closure X = X from hX]⟩
  rw [Nat.lt_iff_add_one_le, ← rk_insert_of_notMem hz]
  exact rk_mono M (Set.insert_subset hzY hXY.1)

omit [Fintype α] in
lemma rk_of_indep (hX : M.Indep X) : rk M X = X.ncard := by
  rw [rk, hX.eRk_eq_encard]
  rfl

omit [Fintype α] in
lemma closed_closure (M : Matroid α) (X : Set α) : Closed M (M.closure X) :=
  M.closure_closure X

omit [Fintype α] in
lemma closed_inter (hM : M.E = Set.univ) (hX : Closed M X) (hY : Closed M Y) :
    Closed M (X ∩ Y) := by
  refine Set.Subset.antisymm (Set.subset_inter ?_ ?_) (M.subset_closure _ (by simp [hM]))
  · exact (M.closure_subset_closure Set.inter_subset_left).trans (le_of_eq hX)
  · exact (M.closure_subset_closure Set.inter_subset_right).trans (le_of_eq hY)

end Rota.Girth
