import Arithmetic.Bases.Binary.RotaBinOrbit
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Data.Set.Card

/-!
# Exhaustion by orbit counting

The 885 certified disjoint families of invertible matrices contain in total
at least as many matrices as the order of GL(5,2).
-/
open Matrix Function
open scoped Classical
noncomputable section
namespace Rota.Field5.Binary.Orbit

set_option maxRecDepth 5000
set_option maxHeartbeats 900000

private theorem arbitrary_card (n : ℕ) (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] :
    ∃ U : Finset (Matrix (Fin n) (Fin n) 𝔽),
      U.card = Nat.card (GL (Fin n) 𝔽) ∧ ∀ M, M ∈ U ↔ M.det ≠ 0 := by
  let S : Set (Matrix (Fin n) (Fin n) 𝔽) := { M | M.det ≠ 0 }
  have hs := Set.toFinite S
  let e : S ≃ GL (Fin n) 𝔽 :=
    { toFun := fun M ↦ GeneralLinearGroup.mkOfDetNeZero M.val M.property
      invFun := fun M ↦ ⟨M.val,M.det_ne_zero⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Units.ext rfl }
  refine ⟨hs.toFinset,?_,fun M ↦ hs.mem_toFinset⟩
  rw [← Set.ncard_eq_toFinset_card S hs,← Nat.card_coe_set_eq]
  exact Nat.card_congr e

private theorem invertible_card :
    ∃ U : Finset (Mat K), U.card = 9999360 ∧ ∀ M, M ∈ U ↔ M.det ≠ 0 := by
  obtain ⟨U,hU,hm⟩ := arbitrary_card 5 K
  refine ⟨U,hU.trans ?_,hm⟩
  rw [Matrix.card_GL_field,ZMod.card]
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty]
  decide

private theorem cover_aux (L : List (Idx → ℕ))
    (hdist : ∀ {z w p q}, z ∈ L → w ∈ L →
      relabel (decode z) p = relabel (decode w) q → z = w)
    (hne : ∀ {z}, z ∈ L → (decode z).det ≠ 0)
    (hlower : ∀ {z}, z ∈ L → size z ≤ (orbit z).card)
    (hnodup : L.Nodup) (hsize : (L.map size).sum = 9999360)
    {A : Mat K} (h : A.det ≠ 0) :
    ∃ z ∈ L, ∃ p : G, relabel (decode z) p = A := by
  obtain ⟨U,hU,hm⟩ := invertible_card
  have hd : (↑L.toFinset : Set (Idx → ℕ)).PairwiseDisjoint orbit := by
    intro z hz w hw hwne
    change Disjoint (orbit z) (orbit w)
    apply Finset.disjoint_left.mpr
    intro M hM hM'
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hM
    obtain ⟨q,_,he⟩ := Finset.mem_image.mp hM'
    exact hwne (hdist (List.mem_toFinset.mp hz) (List.mem_toFinset.mp hw) he.symm)
  have he : L.toFinset.biUnion orbit = U := by
    apply Finset.eq_of_subset_of_card_le
    · intro M hM
      obtain ⟨z,hz,hM⟩ := Finset.mem_biUnion.mp hM
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hM
      exact (hm _).mpr (relabel_ne (hne (List.mem_toFinset.mp hz)) p)
    · rw [hU,Finset.card_biUnion hd,← hsize,← List.sum_toFinset size
        hnodup]
      exact Finset.sum_le_sum fun _ hz ↦ hlower (List.mem_toFinset.mp hz)
  have hmA : A ∈ L.toFinset.biUnion orbit := by
    rw [he]
    exact (hm _).mpr h
  obtain ⟨z,hz,hM⟩ := Finset.mem_biUnion.mp hmA
  obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hM
  exact ⟨z,List.mem_toFinset.mp hz,p,hp⟩

theorem cover {A : Mat K} (h : A.det ≠ 0) :
    ∃ z ∈ reps, ∃ p : G, relabel (decode z) p = A :=
  cover_aux reps same_rep decode_ne orbit_lower (List.Nodup.of_map key rep_nodup) reps_size h

end Rota.Field5.Binary.Orbit
