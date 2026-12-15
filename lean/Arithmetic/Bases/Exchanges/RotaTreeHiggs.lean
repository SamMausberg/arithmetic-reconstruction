import Arithmetic.Bases.LabelledGirth.RotaGirthPlantDef
import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# The finite Higgs lift needed to prescribe entries

The chosen row labels must be independent in the original matroid and
span its quotient by a flat. When their cardinality is fixed, the two
conditions define the bases of a matroid. We prove exchange directly so
that labels of the contracted flat are permitted among the chosen labels.
-/

noncomputable section
namespace Rota.Girth

open Matroid Set

variable {α : Type*} {M : Matroid α} {F X Y : Set α} {r : ℕ}

def LiftBase (M : Matroid α) (F : Set α) (r : ℕ) (B : Set α) : Prop :=
  M.Indep B ∧ B.ncard = r ∧ rk M (F ∪ B) = rk M Set.univ

variable [Fintype α]

namespace LiftBase

private lemma exterior (hlt : rk M X < rk M Y) : ∃ y ∈ Y, y ∉ M.closure X := by
  by_contra! hn
  have he : Y ⊆ M.closure X := fun _ hy ↦ hn _ hy
  exact hlt.not_ge ((rk_mono M he).trans_eq (rk_closure M _))

private lemma exchange (hM : M.E = Set.univ) :
    Matroid.ExchangeProperty (LiftBase M F r) := by
  intro X Y hX hY x hx
  let R := X \ {x}
  have hR : M.Indep R := hX.1.subset Set.diff_subset
  have hsize : R.ncard + 1 = r := (Set.ncard_diff_singleton_add_one hx.1).trans hX.2.1
  have he : ∃ y ∈ Y, y ∉ M.closure R ∧ rk M (F ∪ insert y R) = rk M Set.univ := by
    by_cases hs : rk M (F ∪ R) = rk M Set.univ
    · have hlt : rk M R < rk M Y := by
        rw [rk_of_indep hR, rk_of_indep hY.1, hY.2.1, ← hsize]
        exact Nat.lt_succ_self _
      obtain ⟨y, hy, ho⟩ := exterior hlt
      refine ⟨y,hy,ho,le_antisymm (rk_mono M (Set.subset_univ _)) ?_⟩
      rw [← hs]
      exact rk_mono M (Set.union_subset_union_right F (Set.subset_insert _ _))
    · have hlt : rk M (F ∪ R) < rk M (F ∪ Y) := by
        rw [hY.2.2]
        exact lt_of_le_of_ne (rk_mono M (Set.subset_univ _)) hs
      obtain ⟨y, hy, ho⟩ := exterior hlt
      have hy' : y ∈ Y := hy.resolve_left (fun hf ↦
        ho (M.mem_closure_of_mem (Or.inl hf) (by simp [hM])))
      refine ⟨y,hy',fun h ↦ ho (M.closure_mono Set.subset_union_right h),?_⟩
      rw [Set.union_insert, rk_insert_of_notMem (show y ∈ M.E \ M.closure (F ∪ R) from
        ⟨by simp [hM],ho⟩)]
      have hx' : x ∉ M.closure (F ∪ R) := by
        intro hi
        have hk : F ∪ X = insert x (F ∪ R) := by
          rw [← Set.union_insert]
          simp [R,Set.insert_diff_singleton,Set.insert_eq_of_mem hx.1]
        apply hs
        rw [← hX.2.2, hk, ← rk_closure M (insert x _),
          Matroid.closure_insert_eq_of_mem_closure hi, rk_closure]
      rw [← rk_insert_of_notMem (show x ∈ M.E \ M.closure (F ∪ R) from
        ⟨by simp [hM],hx'⟩), ← Set.union_insert]
      simpa only [R,Set.insert_diff_singleton,Set.insert_eq_of_mem hx.1] using hX.2.2
  obtain ⟨y,hy,ho,hs⟩ := he
  have hr : y ∉ R := fun h ↦ ho (M.mem_closure_of_mem h (by simp [hM]))
  have hn : y ∉ X := fun h ↦ hr ⟨h,fun e ↦ hx.2 ((show y = x from e) ▸ hy)⟩
  exact ⟨y,⟨hy,hn⟩,(hR.insert_indep_iff_of_notMem hr).mpr ⟨by simp [hM],ho⟩,
    (Set.ncard_insert_of_notMem hr).trans hsize,hs⟩

theorem exists_matroid (hM : M.E = Set.univ) (hX : LiftBase M F r X) :
    ∃ N : Matroid α, N.eRank = ↑r ∧ ∀ B, N.IsBase B ↔ LiftBase M F r B := by
  let N := Matroid.ofIsBaseOfFinite (Set.toFinite Set.univ) (LiftBase M F r) ⟨X,hX⟩
    (exchange hM) (fun _ _ ↦ Set.subset_univ _)
  have hb : N.IsBase X := hX
  exact ⟨N,hb.encard_eq_eRank.symm.trans ((Set.toFinite X).cast_ncard_eq.symm.trans
    (congrArg Nat.cast hX.2.1)),fun _ ↦ Iff.rfl⟩

end LiftBase
end Rota.Girth
