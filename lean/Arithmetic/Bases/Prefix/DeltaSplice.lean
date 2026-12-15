import Arithmetic.Bases.Prefix.DeltaThree
import Mathlib.Data.Fintype.Prod

/-! Bookkeeping for a sequence of two-column choices. -/
open Set Function
noncomputable section

namespace Rota.Delta

/-- Columns completed before the terminal block. -/
abbrev Early (h : ℕ) := Fin h × Bool

variable {α : Type*} {h s : ℕ}

/-- The positions starting at level s. -/
def suffix (h s : ℕ) : Set (Early h) := {i | s ≤ i.1.val}

@[simp] lemma suffix_all (h : ℕ) : suffix h 0 = univ := by
  ext; simp [suffix]

@[simp] lemma suffix_end (h : ℕ) : suffix h h = ∅ := by
  ext p
  simp [suffix]

/-- Reserve a distinct item of A at each position of D. -/
def Takes {ι : Type*} (f : ι → α) (D : Set ι) (A : Set α) : Prop :=
  MapsTo f D A ∧ InjOn f D

lemma takes_univ {ι : Type*} {f : ι → α} {A : Set α} :
    Takes f univ A ↔ (∀ i, f i ∈ A) ∧ Injective f := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun _ ↦ h₁ (mem_univ _), fun _ _ h ↦ h₂ (mem_univ _) (mem_univ _) h⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun _ _ ↦ h₁ _, h₂.injOn⟩

lemma takes_empty {ι : Type*} (f : ι → α) (A : Set α) : Takes f ∅ A :=
  ⟨mapsTo_empty _ _, injOn_empty _⟩

/-- Add the two selections at a level to the already assigned later positions. -/
def splice (s : ℕ) (x y : α) (f : Early h → α) (i : Early h) : α :=
  if i.1.val = s then if i.2 then y else x else f i

lemma splice_later {i : Early h} (p : i ∈ suffix h (s+1))
    (x y : α) (f : Early h → α) : splice s x y f i = f i := by
  have hh : i.1.val ≠ s := by
    change s+1 ≤ i.1.val at p
    omega
  simp [splice,hh]

lemma at_step (hs : s < h) (i : Early h) (hi : i ∈ suffix h s) :
    i = (⟨s,hs⟩,false) ∨ i = (⟨s,hs⟩,true) ∨ i ∈ suffix h (s+1) := by
  obtain ⟨⟨j,hj⟩,b⟩ := i
  change s ≤ j at hi
  rcases hi.eq_or_lt with he | he
  · subst j
    cases b <;> simp
  · exact Or.inr (Or.inr he)

@[simp] lemma splice_zero (hs : s < h) (x y : α) (f : Early h → α) :
    splice s x y f (⟨s,hs⟩,false) = x := by simp [splice]

@[simp] lemma splice_one (hs : s < h) (x y : α) (f : Early h → α) :
    splice s x y f (⟨s,hs⟩,true) = y := by simp [splice]

lemma splice_takes {X : Set α} {x y : α} {f : Early h → α}
    (hs : s < h) (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y)
    (hf : Takes f (suffix h (s+1)) (X \ {x,y})) :
    Takes (splice s x y f) (suffix h s) X := by
  constructor
  · intro i hi
    rcases at_step hs i hi with rfl | rfl | hh
    · simpa using hx
    · simpa using hy
    · rw [splice_later hh]
      exact (hf.1 hh).1
  · have hl : ∀ i ∈ suffix h (s+1), f i ≠ x ∧ f i ≠ y := by
      intro i hi
      simpa using (hf.1 hi).2
    intro i hi j hj hij
    rcases at_step hs i hi with rfl | rfl | hi' <;>
      rcases at_step hs j hj with rfl | rfl | hj'
    · rfl
    · exact (hn (by simpa using hij)).elim
    · rw [splice_zero,splice_later hj'] at hij
      exact ((hl j hj').1 hij.symm).elim
    · exact (hn (by simpa using hij.symm)).elim
    · rfl
    · rw [splice_one,splice_later hj'] at hij
      exact ((hl j hj').2 hij.symm).elim
    · rw [splice_later hi',splice_zero] at hij
      exact ((hl i hi').1 hij).elim
    · rw [splice_later hi',splice_one] at hij
      exact ((hl i hi').2 hij).elim
    · rw [splice_later hi',splice_later hj'] at hij
      exact hf.2 hi' hj' hij

lemma splice_image (hs : s < h) (x y : α) (f : Early h → α) :
    splice s x y f '' suffix h s = {x,y} ∪ f '' suffix h (s+1) := by
  ext a
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases at_step hs i hi with rfl | rfl | hh
    · simp
    · simp
    · rw [splice_later hh]
      exact Or.inr ⟨i,hh,rfl⟩
  · rintro (hh | ⟨i,hi,rfl⟩)
    · simp only [mem_insert_iff,mem_singleton_iff] at hh
      rcases hh with rfl | rfl
      · exact ⟨(⟨s,hs⟩,false), Nat.le_refl s, splice_zero _ _ _ _⟩
      · exact ⟨(⟨s,hs⟩,true), Nat.le_refl s, splice_one _ _ _ _⟩
    · exact ⟨i,Nat.le_trans (Nat.le_succ _) hi,splice_later hi _ _ _⟩

lemma splice_unused (hs : s < h) (x y : α) (f : Early h → α) (X : Set α) :
    X \ (splice s x y f '' suffix h s) = (X \ {x,y}) \ (f '' suffix h (s+1)) := by
  rw [splice_image hs]
  ext a
  simp only [mem_diff, mem_union]
  tauto

end Rota.Delta
