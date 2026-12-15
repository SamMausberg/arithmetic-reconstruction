import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card

/-!
# From a Lipschitz selection to independent functions

We keep the two question words in the output metric, as in (1.1) of
"Fifteen answers at every question". Stability is imposed only on
single-bit changes. No premise says that either output is local.
The final equivalence identifies the two solution types, including
the empty case. The clause lemma works for every arity.
-/

namespace Sections17

abbrev Word (I : Type) := I → Bool

def edge {I : Type} (x y : Word I) : Prop :=
  ∃ i, x i ≠ y i ∧ ∀ k, k ≠ i → x k = y k

lemma edge.ne {I : Type} {x y : Word I} (h : edge x y) : x ≠ y := by
  obtain ⟨_, h, _⟩ := h
  exact fun e => h (congrFun e _)

lemma cube_constant {I A : Type} [Fintype I] (f : Word I → A)
    (h : ∀ x y, edge x y → f x = f y) (x y : Word I) : f x = f y := by
  classical
  suffices aux : ∀ s : Finset I, ∀ u : Word I, (∀ j, j ∉ s → u j = y j) → f u = f y by
    exact aux Finset.univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u hu
    exact congrArg f (funext fun j => hu j (by simp))
  | @insert i s _ ih =>
    intro u hu
    by_cases hi : u i = y i
    · apply ih
      intro j hj
      by_cases he : j = i
      · rwa [he]
      · exact hu j (by simp [he, hj])
    · let v := Function.update u i (y i)
      have hev : edge u v := by
        refine ⟨i, by simpa [v] using hi, ?_⟩
        intro j hj
        simp [v,hj]
      rw [h u v hev]
      apply ih
      intro j hj
      by_cases he : j = i
      · simp [he,v]
      · exact (Function.update_of_ne he _ _).trans (hu j (by simp [he,hj]))

variable {I J A B : Type}
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B]

abbrev Plan (I J A B : Type) := Word I → Word J → A × B

def cost (x x' : Word I) (y y' : Word J) (a a' : A × B) : ℕ :=
  (if (x,a.1) = (x',a'.1) then 0 else 1) +
  (if (y,a.2) = (y',a'.2) then 0 else 1)

def stable (f : Plan I J A B) : Prop :=
  (∀ x x' y, edge x x' → cost x x' y y (f x y) (f x' y) ≤ 1) ∧
  (∀ x y y', edge y y' → cost x x y y' (f x y) (f x y') ≤ 1)

def pair (p : (Word I → A) × (Word J → B)) : Plan I J A B :=
  fun x y => (p.1 x,p.2 y)

def read (f : Plan I J A B) : (Word I → A) × (Word J → B) :=
  (fun x => (f x (fun _ => false)).1, fun y => (f (fun _ => false) y).2)

theorem independent (f : Plan I J A B) (hf : stable f) : pair (read f) = f := by
  funext x y
  apply Prod.ext
  · apply cube_constant (fun z => (f x z).1)
    intro z w e
    have h := hf.2 x z w e
    by_contra hn
    simp [cost,e.ne,hn] at h
  · apply cube_constant (fun z => (f z y).2)
    intro z w e
    have h := hf.1 z w y e
    by_contra hn
    simp [cost,e.ne,hn] at h

theorem pair_stable (p : (Word I → A) × (Word J → B)) : stable (pair p) := by
  constructor
  · intro x x' y e
    simp [cost, pair, e.ne]
  · intro x y y' e
    simp [cost, pair, e.ne]

/-- Any relation is allowed. In particular no totality or
unique-continuation promise occurs in this equivalence. -/
def sectionEquiv (R : Word I → Word J → A × B → Prop) :
    {f : Plan I J A B // stable f ∧ ∀ x y, R x y (f x y)} ≃
    {p : (Word I → A) × (Word J → B) // ∀ x y, R x y (p.1 x,p.2 y)} where
  toFun f := ⟨read f.val, by
    intro x y
    change R x y (pair (read f.val) x y)
    rw [independent _ f.property.1]
    exact f.property.2 x y⟩
  invFun p := ⟨pair p.val, pair_stable _, p.property⟩
  left_inv f := Subtype.ext (independent _ f.property.1)
  right_inv _ := rfl

/-- One exclusion per ordered pair r ≤ k. -/
def passes {n : ℕ} (v : Fin n → Bool) (k : Fin n) : Prop :=
  ∀ r ≤ k, v r = true ↔ r = k

theorem first_true {n : ℕ} (v : Fin n → Bool) :
    (∃! k, passes v k) ↔ ∃ r, v r = true := by
  constructor
  · rintro ⟨k,hk,_⟩
    exact ⟨k,(hk k le_rfl).mpr rfl⟩
  · rintro ⟨r,hr⟩
    let s := Finset.univ.filter (fun i => v i = true)
    have hs : s.Nonempty := ⟨r,by simp [s,hr]⟩
    let k := s.min' hs
    have vK : v k = true := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have least (j) (hj : v j = true) : k ≤ j :=
      s.min'_le j (by simp [s,hj])
    refine ⟨k, ?_, ?_⟩
    · intro j le
      exact ⟨fun h => le_antisymm le (least j h),fun e => e.symm ▸ vK⟩
    · intro j hj
      exact ((hj k (least j ((hj j le_rfl).mpr rfl))).mp vK).symm

end Sections17
