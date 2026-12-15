import Arithmetic.Bases.Arrays.RotaPalette
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin

/-! Descending induction for proper interval recolorings. -/
noncomputable section
namespace Rota
open Set Classical

namespace Shift
variable {A B E : Type*} {l : E → A} {r : E → B} {d : A → ℕ} {c : E → ℕ} {k : ℕ}

lemma membership (a : A) (z : ℕ) :
    change (Move l r c d (k+1) a) (k+1) z ∈ colors k (d a) ↔
    z ∈ colors (k+1) (d a) := by
  have h : d a = k+1 → Move l r c d (k+1) a := .beginAt a
  unfold change colors
  by_cases hm : Move l r c d (k+1) a
  · rw [if_pos hm,Equiv.swap_apply_def]
    split_ifs <;> simp only [mem_Icc, mem_Ico] <;> omega
  · rw [if_neg hm]
    have := mt h hm
    split_ifs <;> simp only [Equiv.refl_apply,mem_Icc,mem_Ico] <;> omega

lemma left (hl : ∀ a, BijOn c {e | l e = a} (colors (k+1) (d a))) (a : A)
    (r : E → B) :
    BijOn (newCol l r c d (k+1)) {e | l e = a} (colors k (d a)) := by
  let perm := change (Move l r c d (k+1) a) (k+1)
  have h (e : E) (he : l e = a) :
      newCol l r c d (k+1) e = perm (c e) := by simp only [newCol,perm,he]
  refine ⟨?_,?_,?_⟩
  · intro e he
    rw [h e he]
    exact (membership a (c e)).mpr ((hl a).mapsTo he)
  · intro e he f hf hef
    rw [h e he,h f hf] at hef
    exact (hl a).injOn he hf (perm.injective hef)
  · intro y hy
    obtain ⟨x,hx⟩ := perm.surjective y
    have hc : x ∈ colors (k+1) (d a) :=
      (membership (c:=c) (l:=l) (r:=r) a x).mp (show perm x ∈ _ from hx.symm ▸ hy)
    obtain ⟨e,he,he'⟩ := (hl a).surjOn hc
    exact ⟨e,he,by rw [h e he,he',hx]⟩

lemma sweep (k : ℕ) (hl : ∀ a, BijOn c {e | l e = a} (colors k (d a)))
    (hr : ∀ b, InjOn c {e | r e = b}) :
    ∃ t : E → ℕ, (∀ a, BijOn t {e | l e = a} (Ico 0 (d a))) ∧
      (∀ b, InjOn t {e | r e = b}) ∧
      (∀ e, t e = 0 ∨ ∃ f, r f = r e ∧ c f = t e) := by
  induction k generalizing c with
  | zero =>
    have h (a : A) : colors 0 (d a) = Ico 0 (d a) := by
      ext x
      unfold colors
      split
      · simp only [mem_Icc,mem_Ico]
        omega
      · rfl
    exact ⟨c,fun a => h a ▸ hl a,hr,fun e => Or.inr ⟨e,rfl,rfl⟩⟩
  | succ k ih =>
    obtain ⟨t,ht,ht',hp⟩ := ih (fun a => left hl a r) (right hl hr)
    refine ⟨t,ht,ht',fun e => ?_⟩
    rcases hp e with h | ⟨f,hf,he⟩
    · exact Or.inl h
    rcases allowed hl hr f with h | ⟨g,hg,hg'⟩
    · exact Or.inl (he.symm.trans h)
    exact Or.inr ⟨g,hg.trans hf,hg'.trans he⟩

end Shift

/-- A proper bipartite edge coloring with initial positive intervals on
the left can shift each such interval down by one. Each right vertex
gains at most the color zero, with no new positive colors. -/
theorem downshift {A B E : Type*} [Finite E] (l : E → A) (r : E → B)
    (col : E → ℕ) (d : A → ℕ)
    (hl : ∀ a, Set.BijOn col {e | l e = a} (Set.Icc 1 (d a)))
    (hr : ∀ b, Set.InjOn col {e | r e = b}) :
    ∃ c : E → ℕ, (∀ a, Set.BijOn c {e | l e = a} (Set.Ico 0 (d a))) ∧
      (∀ b, Set.InjOn c {e | r e = b}) ∧
      (∀ e, c e = 0 ∨ ∃ e', r e' = r e ∧ col e' = c e) := by
  letI := Fintype.ofFinite E
  let k := Finset.univ.sup col
  have hd (a : A) : d a ≤ k := by
    by_cases h : d a = 0
    · simp [h]
    obtain ⟨e,_,he⟩ := (hl a).surjOn (show d a ∈ Icc 1 (d a) from ⟨by omega, le_rfl⟩)
    exact he ▸ (Finset.le_sup (f:=col) (Finset.mem_univ e))
  exact Shift.sweep (d:=d) k (fun a => by simpa [Shift.colors,hd a] using hl a) hr

end Rota
