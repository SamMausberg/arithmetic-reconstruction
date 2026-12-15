import Arithmetic.Bases.LabelledGirth.RotaGirthRank
import Arithmetic.Bases.Arrays.RotaPartial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank costs of creating a dependency

For fixed T, the contraction rank of T drops every time a new dependency
is created even on a subset of T. A second use of the same observation
will bound the load of an individual destination.
-/
noncomputable section
namespace Rota.Charge
open Matroid Girth Path Partial
open scoped Classical
variable {α ι : Type*} {M : Matroid α} {A B T E : Set α} {x : α}

open Set

def due (M : Matroid α) (A T : Set α) : ℕ := rk M (A ∪ T) - rk M A

variable [Fintype α]

lemma rk_submod (M : Matroid α) (A B : Set α) :
    rk M (A ∩ B) + rk M (A ∪ B) ≤ rk M A + rk M B := by
  have h := M.eRk_inter_add_eRk_union_le A B
  have ht := ENat.toNat_le_toNat h (by
    rw [← ENat.coe_toNat (rk_finite M A),← ENat.coe_toNat (rk_finite M B),← Nat.cast_add]
    exact ENat.coe_ne_top _)
  rw [ENat.toNat_add (rk_finite M _) (rk_finite M _),
      ENat.toNat_add (rk_finite M _) (rk_finite M _)] at ht
  exact ht

lemma due_mono (M : Matroid α) (T : Set α) (hAB : A ⊆ B) :
    due M B T ≤ due M A T := by
  have h := rk_submod M B (A ∪ T)
  have hi := rk_mono M (Set.subset_inter hAB (Set.subset_union_left (t := T)))
  rw [← union_assoc,Set.union_eq_self_of_subset_right hAB] at h
  unfold due
  omega

lemma due_size (M : Matroid α) (A T : Set α) : due M A T ≤ T.ncard := by
  have h := rk_submod M A T
  have hs : rk M T ≤ T.ncard :=
    ENat.toNat_le_toNat (M.eRk_le_encard _) (Set.encard_ne_top_iff.mpr (Set.toFinite T))
  unfold due
  omega

lemma due_drop (hAB : A ⊆ B) (hx : x ∈ M.E)
    (ho : x ∉ M.closure A) (hin : x ∈ M.closure (A ∪ T)) (hb : x ∈ M.closure B) :
    due M B T + 1 ≤ due M A T := by
  have hs := due_mono M T (Set.insert_subset (Set.mem_insert x B)
    (hAB.trans (Set.subset_insert x B)))
  have hb' : rk M (insert x B) = rk M B := by
    rw [← rk_closure,M.closure_insert_eq_of_mem_closure hb,rk_closure]
  have hb'' : rk M (B ∪ T) ≤ rk M (insert x B ∪ T) :=
    rk_mono M (Set.union_subset_union_left T (Set.subset_insert x B))
  have he : rk M (insert x A ∪ T) = rk M (A ∪ T) := by
    rw [Set.insert_union,← rk_closure,M.closure_insert_eq_of_mem_closure hin,rk_closure]
  have hi : rk M (insert x A) = rk M A + 1 := rk_insert_of_notMem ⟨hx,ho⟩
  have hu := rk_mono M (Set.subset_union_left (s := insert x A) (t := T))
  unfold due at hs ⊢
  omega

lemma due_split (M : Matroid α) (A : Set α) (h : E ⊆ T) :
    due M A E + due M (A ∪ E) T = due M A T := by
  have hm := rk_mono M (Set.subset_union_left (s := A) (t := E))
  have hn := rk_mono M (Set.union_subset_union_right A h)
  unfold due
  rw [union_assoc, Set.union_eq_self_of_subset_left h]
  omega

lemma due_new_dependency (hAB : A ⊆ B) (hET : E ⊆ T) (hx : x ∈ M.E)
    (ho : x ∉ M.closure (A ∪ E)) (hin : x ∈ M.closure (A ∪ T))
    (hb : x ∈ M.closure (B ∪ E)) :
    due M B T + 1 ≤ due M A T := by
  have h₁ := due_mono M E hAB
  have h₂ := due_drop (Set.union_subset_union_left E hAB) hx ho
    (T := T) (by rwa [union_assoc,Set.union_eq_self_of_subset_left hET]) hb
  rw [← due_split M B hET,← due_split M A hET]
  omega

end Rota.Charge
