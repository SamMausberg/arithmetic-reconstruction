import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite integer polymatroids

An item will usually be a whole set of possible representatives, so its rank
need not be at most one. Independence means that Rado's inequalities hold.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

/-- A normalized monotone submodular function with nonnegative integer values. -/
structure Rank (α : Type*) [DecidableEq α] where
  val : Finset α → ℕ
  empty : val ∅ = 0
  mono : ∀ {X Y}, X ⊆ Y → val X ≤ val Y
  sub : ∀ X Y, val (X ∩ Y) + val (X ∪ Y) ≤ val X + val Y

namespace Rank

variable {α : Type*} [DecidableEq α]

instance : CoeFun (Rank α) (fun _ ↦ Finset α → ℕ) := ⟨Rank.val⟩

variable {R : Rank α} {A B C D : Finset α} {x : α}

@[simp] theorem val_empty (R : Rank α) : R ∅ = 0 := R.empty

theorem subadd (R : Rank α) (A B : Finset α) : R (A ∪ B) ≤ R A + R B :=
  (Nat.le_add_left _ _).trans (R.sub A B)

/-- The marginal rank of a fixed set can only decrease under enlargement. -/
theorem marginal (R : Rank α) (h : A ⊆ B) (C : Finset α) :
    R (B ∪ C) + R A ≤ R B + R (A ∪ C) := by
  have hi := R.mono (subset_inter h (show A ⊆ A ∪ C from subset_union_left))
  have hu : B ∪ (A ∪ C) = B ∪ C := by
    rw [← union_assoc, union_eq_left.mpr h]
  have hs := R.sub B (A ∪ C)
  rw [hu] at hs
  omega

/-- Adding all items of `B` contributes no rank to `A`. -/
def Spans (R : Rank α) (A B : Finset α) : Prop := R (A ∪ B) = R A

theorem Spans.of_subset (R : Rank α) (h : B ⊆ A) : R.Spans A B := by
  rw [Spans, union_eq_left.mpr h]

theorem Spans.refl (R : Rank α) (A : Finset α) : R.Spans A A := .of_subset R Subset.rfl

theorem Spans.eq (h : R.Spans A B) : R (A ∪ B) = R A := h

theorem Spans.le (h : R.Spans A B) : R B ≤ R A :=
  (R.mono (show B ⊆ A ∪ B from subset_union_right)).trans_eq h.eq

theorem Spans.mono (h : R.Spans A B) (hAC : A ⊆ C) : R.Spans C B := by
  have hs := R.marginal hAC B
  rw [h.eq] at hs
  exact le_antisymm (Nat.le_of_add_le_add_right hs) (R.mono subset_union_left)

theorem Spans.subset (h : R.Spans A B) (hCB : C ⊆ B) : R.Spans A C :=
  le_antisymm ((R.mono (union_subset_union_right hCB)).trans_eq h.eq) (R.mono subset_union_left)

theorem Spans.union (h : R.Spans A B) (h' : R.Spans A C) : R.Spans A (B ∪ C) := by
  rw [Spans, ← union_assoc, (h'.mono (show A ⊆ A ∪ B from subset_union_left)).eq, h.eq]

theorem Spans.trans (h : R.Spans A B) (h' : R.Spans B C) : R.Spans A C := by
  have he := (h'.mono (show B ⊆ A ∪ B from subset_union_right)).eq
  rw [h.eq] at he
  exact le_antisymm ((R.mono (union_subset_union_left subset_union_left)).trans_eq he)
    (R.mono subset_union_left)

theorem Spans.reverse (h : R.Spans A B) (he : R A ≤ R B) : R.Spans B A := by
  rw [Spans, union_comm, h.eq, le_antisymm he h.le]

theorem Spans.of_forall (h : ∀ x ∈ B, R.Spans A {x}) : R.Spans A B := by
  induction B using Finset.induction_on with
  | empty => exact .of_subset R (empty_subset _)
  | @insert x B _ ih =>
    rw [← singleton_union]
    exact (h x (mem_insert_self _ _)).union (ih fun y hy ↦ h y (mem_insert_of_mem hy))

theorem spans_singleton_iff : R.Spans A {x} ↔ R (insert x A) = R A := by
  rw [Spans, union_singleton]

/-- Equality of closures, expressed without a separate closure operator. -/
def Same (R : Rank α) (A B : Finset α) : Prop := R.Spans A B ∧ R.Spans B A

theorem Same.refl (R : Rank α) (A : Finset α) : R.Same A A := ⟨.refl _ _, .refl _ _⟩

theorem Same.symm (h : R.Same A B) : R.Same B A := ⟨h.2, h.1⟩

theorem Same.trans (h : R.Same A B) (h' : R.Same B C) : R.Same A C :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem Same.eq (h : R.Same A B) : R A = R B := le_antisymm h.2.le h.1.le

theorem Same.union (h : R.Same A B) (h' : R.Same C D) : R.Same (A ∪ C) (B ∪ D) :=
  ⟨(h.1.mono subset_union_left).union (h'.1.mono subset_union_right),
    (h.2.mono subset_union_left).union (h'.2.mono subset_union_right)⟩

/-- Independent representability of a set of items. -/
def Indep (R : Rank α) (A : Finset α) : Prop := ∀ B ⊆ A, B.card ≤ R B

/-- A set attaining equality in the independence inequalities. -/
def Tight (R : Rank α) (A : Finset α) : Prop := R A = A.card

theorem Indep.subset (h : R.Indep A) (hBA : B ⊆ A) : R.Indep B :=
  fun _ hs ↦ h _ (hs.trans hBA)

theorem Indep.le (h : R.Indep A) : A.card ≤ R A := h _ Subset.rfl

@[simp] theorem indep_empty (R : Rank α) : R.Indep ∅ := by
  intro B h
  simp [subset_empty.mp h]

@[simp] theorem tight_empty (R : Rank α) : R.Tight ∅ := by simp [Tight]

theorem Tight.eq (h : R.Tight A) : R A = A.card := h

theorem Tight.union_inter (hA : R.Tight A) (hB : R.Tight B) (hi : R.Indep (A ∪ B)) :
    R.Tight (A ∪ B) ∧ R.Tight (A ∩ B) := by
  have hs := R.sub A B
  have hc := card_union_add_card_inter A B
  have hu := hi.le
  have hn := hi (A ∩ B) (inter_subset_left.trans subset_union_left)
  unfold Tight at *
  omega

theorem Tight.union (hA : R.Tight A) (hB : R.Tight B) (hi : R.Indep (A ∪ B)) :
    R.Tight (A ∪ B) := (hA.union_inter hB hi).1

theorem Tight.inter (hA : R.Tight A) (hB : R.Tight B) (hi : R.Indep (A ∪ B)) :
    R.Tight (A ∩ B) := (hA.union_inter hB hi).2

/-- A common obstruction survives intersecting two tight supports. -/
theorem Tight.spans_inter (hA : R.Tight A) (hB : R.Tight B) (hi : R.Indep (A ∪ B))
    (hAC : R.Spans A C) (hBC : R.Spans B C) : R.Spans (A ∩ B) C := by
  have hs := R.sub (A ∪ C) (B ∪ C)
  rw [← inter_union_distrib_right, hAC.eq, hBC.eq] at hs
  have hu := R.mono (show A ∪ B ⊆ (A ∪ C) ∪ (B ∪ C) from
    union_subset_union subset_union_left subset_union_left)
  have he := R.mono (show A ∩ B ⊆ A ∩ B ∪ C from subset_union_left)
  have hc := card_union_add_card_inter A B
  have htu := hA.union hB hi
  have hti := hA.inter hB hi
  unfold Tight Spans at *
  omega

/-- Failure of an insertion is witnessed by a tight subset spanning the new item. -/
theorem Indep.blocker (hi : R.Indep A) (hf : ¬ R.Indep (insert x A)) :
    ∃ B ⊆ A, R.Tight B ∧ R.Spans B {x} := by
  unfold Indep at hf
  push Not at hf
  obtain ⟨B, hb, hlt⟩ := hf
  have hx : x ∈ B := by
    by_contra hn
    have hBA : B ⊆ A := fun y hy ↦ (mem_insert.mp (hb hy)).resolve_left
      (fun he ↦ hn (he ▸ hy))
    exact hlt.not_ge (hi _ hBA)
  have hsub : B.erase x ⊆ A := by
    intro y hy
    exact (mem_insert.mp (hb (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
  have hlow := hi _ hsub
  have hle := R.mono (erase_subset x B)
  have hcard := card_erase_add_one hx
  refine ⟨B.erase x, hsub, ?_, ?_⟩
  · unfold Tight
    omega
  · rw [spans_singleton_iff, insert_erase hx]
    omega

theorem Indep.insert_of_not_spans (hi : R.Indep A) (h : ¬ R.Spans A {x}) :
    R.Indep (insert x A) := by
  by_contra hf
  obtain ⟨_, hb, _, hs⟩ := hi.blocker hf
  exact h (hs.mono hb)

theorem Tight.blocks (ht : R.Tight B) (hs : R.Spans B {x}) (hx : x ∉ B)
    (hsub : insert x B ⊆ A) : ¬ R.Indep A := by
  intro h
  have hle := h _ hsub
  rw [card_insert_of_notMem hx, spans_singleton_iff.mp hs, ht.eq] at hle
  omega

end Rank
end Rota.Binary
