import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max

/-!
Integral polymatroid ranks on finite subsets. The two operations
below contract a whole subset or take just one unit at an element.
-/
namespace ExactStorage

structure PolyRank (E : Type*) [DecidableEq E] where
  val : Finset E → ℕ
  zero : val ∅ = 0
  mono : ∀ {s t}, s ⊆ t → val s ≤ val t
  submod : ∀ s t, val (s ∪ t) + val (s ∩ t) ≤ val s + val t

namespace PolyRank
variable {E : Type*} [DecidableEq E]
instance : CoeFun (PolyRank E) (fun _ => Finset E → ℕ) := ⟨val⟩

@[simp] lemma empty (r : PolyRank E) : r ∅ = 0 := r.zero

lemma loops (r : PolyRank E) (s : Finset E) (h : ∀ e ∈ s, r {e} = 0) : r s = 0 := by
  induction s using Finset.induction_on with
  | empty => exact r.zero
  | @insert a t _ ih =>
    have z := h a (Finset.mem_insert_self _ _)
    have w := ih (fun e he => h e (Finset.mem_insert_of_mem he))
    have p := r.submod {a} t
    rw [Finset.singleton_union,z,w] at p
    omega

def contract (r : PolyRank E) (a : Finset E) : PolyRank E where
  val s := r (s ∪ a) - r a
  zero := by simp
  mono := fun h => Nat.sub_le_sub_right
    (r.mono (Finset.union_subset_union h (Finset.Subset.refl _))) _
  submod s t := by
    have p := r.submod (s ∪ a) (t ∪ a)
    rw [show s ∪ a ∪ (t ∪ a) = s ∪ t ∪ a from by
      ext x; simp only [Finset.mem_union]; tauto,
      show (s ∪ a) ∩ (t ∪ a) = s ∩ t ∪ a from by
      ext x; simp only [Finset.mem_union,Finset.mem_inter]; tauto] at p
    have l : r a ≤ r (s ∩ t ∪ a) := r.mono Finset.subset_union_right
    have u : r a ≤ r (s ∪ t ∪ a) := r.mono Finset.subset_union_right
    omega

lemma contract_val (r : PolyRank E) (a s : Finset E) :
    r.contract a s = r (s ∪ a) - r a := rfl

lemma contract_join (r : PolyRank E) (s a : Finset E) :
    r (s ∩ a) + r.contract a (s \ a) ≤ r s := by
  rw [contract_val,show s \ a ∪ a = s ∪ a by
    ext x; simp only [Finset.mem_union,Finset.mem_sdiff]; tauto]
  have h := r.submod s a
  have l : r a ≤ r (s ∪ a) := r.mono Finset.subset_union_right
  omega

def dec (r : PolyRank E) (e : E) (s : Finset E) :=
  min (r s) (r (insert e s) - 1)

lemma dec_le (r : PolyRank E) (e : E) (s : Finset E) : r.dec e s ≤ r s := min_le_left _ _

lemma le_dec (r : PolyRank E) (e : E) (s : Finset E) : r s ≤ r.dec e s + 1 := by
  have p := r.mono (Finset.subset_insert e s)
  unfold dec
  omega

lemma insert_pos {r : PolyRank E} {e : E} (h : 0 < r {e}) (s : Finset E) :
    0 < r (insert e s) :=
  h.trans_le (r.mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))

lemma dec_mixed {r : PolyRank E} {e : E} (h : 0 < r {e}) (s t : Finset E) :
    r.dec e (s ∪ t) + r.dec e (s ∩ t) ≤ r (insert e s) - 1 + r t := by
  have p := r.submod (insert e s) t
  rw [Finset.insert_union] at p
  have m : r (s ∩ t) ≤ r (insert e s ∩ t) :=
    r.mono (Finset.inter_subset_inter (Finset.subset_insert _ _) (Finset.Subset.refl _))
  have z := insert_pos h (s ∪ t)
  unfold dec
  omega

lemma dec_submod {r : PolyRank E} {e : E} (h : 0 < r {e}) (s t : Finset E) :
    r.dec e (s ∪ t) + r.dec e (s ∩ t) ≤ r.dec e s + r.dec e t := by
  have a := dec_mixed h s t
  have b := dec_mixed h t s
  rw [Finset.union_comm t s,Finset.inter_comm t s] at b
  have p := r.submod s t
  have q := r.submod (insert e s) (insert e t)
  rw [←Finset.insert_inter_distrib,show insert e s ∪ insert e t = insert e (s ∪ t) by
    simp only [Finset.insert_union,Finset.union_insert,Finset.insert_idem]] at q
  have u := insert_pos h (s ∪ t)
  have i := insert_pos h (s ∩ t)
  unfold dec at *
  omega

def takeOne (r : PolyRank E) (e : E) (h : 0 < r {e}) : PolyRank E where
  val := r.dec e
  zero := by simp [dec]
  mono := fun p => min_le_min (r.mono p) (Nat.sub_le_sub_right
    (r.mono (Finset.insert_subset_insert e p)) _)
  submod := dec_submod h

lemma takeOne_val (r : PolyRank E) (e : E) (h : 0 < r {e}) (s : Finset E) :
    r.takeOne e h s = r.dec e s := rfl

def Feasible (r : PolyRank E) (s : Finset E) (x : E → ℕ) : Prop :=
  ∀ t ⊆ s, (∑ e ∈ t, x e) ≤ r t

def plusOne (x : E → ℕ) (e : E) (i : E) := x i + if i = e then 1 else 0

lemma sum_plusOne (x : E → ℕ) (e : E) (s : Finset E) :
    (∑ i ∈ s, plusOne x e i) = (∑ i ∈ s, x i) + if e ∈ s then 1 else 0 := by
  simp only [plusOne,Finset.sum_add_distrib,Finset.sum_ite_eq']

lemma Feasible.augment {r : PolyRank E} {e : E} {h : 0 < r {e}} {s : Finset E} {x : E → ℕ}
    (f : (r.takeOne e h).Feasible s x) : r.Feasible s (plusOne x e) := by
  intro t ht
  have k := f t ht
  rw [sum_plusOne]
  by_cases he : e ∈ t
  · have a := insert_pos h t
    rw [takeOne_val,dec,Finset.insert_eq_of_mem he] at k
    rw [Finset.insert_eq_of_mem he] at a
    rw [if_pos he]
    omega
  · rw [if_neg he,Nat.add_zero]
    exact k.trans (r.dec_le e t)

end PolyRank
end ExactStorage
