import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Arithmetic.Readers.StoragePolyIntersection

/-!
Double a submodular packing on unordered pairs by introducing both
directed copies of each pair. Intersect the outgoing polymatroid with
its reversal. Uncrossing a minimum cut with its reversed complement
gives nested flags at every vertex.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {I : Type*} [DecidableEq I] [Fintype I]

def flipEdges (s : Finset (I × I)) := Finset.univ.filter (fun e : I × I => e.swap ∈ s)

lemma mem_flip {s : Finset (I × I)} {e : I × I} :
    e ∈ flipEdges s ↔ e.swap ∈ s := by simp [flipEdges]

def opposite (s : Finset (I × I)) := flipEdges (Finset.univ \ s)

lemma mem_opp {s : Finset (I × I)} {e : I × I} :
    e ∈ opposite s ↔ e.swap ∉ s := by simp only [opposite,mem_flip,Finset.mem_sdiff,
      Finset.mem_univ,true_and]

lemma opposite_uncross (s : Finset (I × I)) :
    opposite (s ∩ opposite s) = s ∪ opposite s := by
  ext e
  simp only [mem_opp,Finset.mem_inter,Prod.swap_swap,Finset.mem_union]
  tauto

lemma uncross_flag (s : Finset (I × I)) : s ∩ opposite s ⊆ opposite (s ∩ opposite s) := by
  rw [opposite_uncross]
  exact Finset.inter_subset_left.trans Finset.subset_union_left

namespace PolyRank

def reverse (r : PolyRank (I × I)) : PolyRank (I × I) where
  val s := r (flipEdges s)
  zero := by simp [flipEdges]
  mono := fun h => r.mono (fun _ he => mem_flip.mpr (h (mem_flip.mp he)))
  submod s t := by
    rw [show flipEdges (s ∪ t) = flipEdges s ∪ flipEdges t by ext; simp [mem_flip],
      show flipEdges (s ∩ t) = flipEdges s ∩ flipEdges t by ext; simp [mem_flip]]
    exact r.submod _ _

lemma reverse_val (r : PolyRank (I × I)) (s : Finset (I × I)) :
    r.reverse s = r (flipEdges s) := rfl

def doubleOpt (r : PolyRank (I × I)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s => r s + r (opposite s))

lemma doubleOpt_le (r : PolyRank (I × I)) (s : Finset (I × I)) :
    r.doubleOpt ≤ r s + r (opposite s) := Finset.inf'_le _ (Finset.mem_univ s)

lemma le_doubleOpt {r : PolyRank (I × I)} {x : I × I → ℕ}
    (f : r.Feasible Finset.univ x) (g : r.reverse.Feasible Finset.univ x) :
    (∑ e, x e) ≤ r.doubleOpt :=
  Finset.le_inf' _ _ (fun _ _ => weak_bound f g (Finset.subset_univ _))

theorem double_solution (r : PolyRank (I × I)) :
    ∃ (x : I × I → ℕ) (j : Finset (I × I)),
      r.Feasible Finset.univ x ∧ r.reverse.Feasible Finset.univ x ∧
      (∑ e, x e) = r.doubleOpt ∧ j ⊆ opposite j ∧
      r j + r (opposite j) = r.doubleOpt := by
  obtain ⟨x,t,_,f,g,m⟩ := r.intersection r.reverse Finset.univ
  change (∑ e, x e) = r t + r (opposite t) at m
  have p := le_doubleOpt f g
  have q := r.doubleOpt_le t
  refine ⟨x,t ∩ opposite t,f,g,le_antisymm p (q.trans_eq m.symm),uncross_flag t,?_⟩
  apply le_antisymm _ (r.doubleOpt_le _)
  rw [opposite_uncross,Nat.add_comm]
  exact (r.submod _ _).trans (m.symm.le.trans p)

variable {E : Type*} [DecidableEq E]

omit [DecidableEq I] in
def joint (r : I → PolyRank E) : PolyRank E where
  val s := ∑ i, r i s
  zero := by simp
  mono := fun h => Finset.sum_le_sum (fun i _ => (r i).mono h)
  submod s t := by
    simp only [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => (r i).submod _ _)

end PolyRank
end ExactStorage
end
