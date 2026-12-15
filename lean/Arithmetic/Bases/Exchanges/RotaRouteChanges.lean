import Arithmetic.Bases.Exchanges.RotaRouteMove

/-!
# Implementing a route

The first three columns participate in a cyclic shift along one row.
In a long route a second row is swapped with a fourth column to clear
a collision. The first donor may then change two row entries.
-/

noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H : Set α} {x y z : α}

structure Move (c : α → ι) (p : α → β) (P : ι → ι → Prop)
    (Y Z : ι → ι → α) (j i l m a s : ι) : Prop where
  layout : Layout c Z
  fixed : fixes Y P Z
  same : ∀ k ∉ ({j,l,m,a} : Set ι), ∀ r, Z r k = Y r k
  apart : Apart Y Z j i
  value : Z i j = Y i l
  first : Bump p Y Z l i s
  second : Bump p Y Z m i i
  third : (∀ k, Z k a = Y k a) ∨ (¬ P s a ∧ Bump p Y Z a s s)

lemma Choice.transport (h : Choice p P X j i l m s a)
    (hj : Y i j = X i j) (hl : ∀ k, Y k l = X k l)
    (hm : ∀ k, Y k m = X k m) (ha : ∀ k, Y k a = X k a) :
    Choice p P Y j i l m s a := by
  refine ⟨h.free,?_,?_⟩
  · have hv := h.absent
    simpa only [seen,hj,hm] using hv
  · have hv := h.route
    simpa only [seen,hl,hm,ha] using hv

lemma Choice.perform (h : Choice p P Y j i l m s a) (hY : Layout c Y) (hc : Clean p Y)
    (hp : ¬ P i j) (hq : ¬ P i l) (hlj : l ≠ j) (hmj : m ≠ j) (hml : m ≠ l)
    (haj : a ≠ j) (hal : a ≠ l) (ham : a ≠ m) :
    ∃ Z, Move c p P Y Z j i l m a s := by
  let U := rotate Y i j l m
  have hU : Layout c U := rotate_layout hY _ _ _ _
  have hf : fixes Y P U := rotate_fixes Y hp hq h.free
  have hv : U i j = Y i l := rotate_first Y i hlj hmj
  have hw : U i l = Y i m := rotate_second Y i hmj hml
  have hu : U i m = Y i j := rotate_third Y _ _ _ _
  have hsame (k : ι) (hk : k ∉ ({j,l,m,a} : Set ι)) (r : ι) : U r k = Y r k := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hk
    exact rotate_other hk.1 hk.2.1 hk.2.2.1
  rcases h.route with ho | ⟨hsi,hsl,hsa,he,ho,ho'⟩
  · refine ⟨U,hU,hf,hsame,rotate_apart _ _ _ _ _ _,hv,?_,?_,Or.inl ?_⟩
    · apply Bump.one hc (rotate_apart _ _ _ _ _ _)
      rw [rotate_second Y i hmj hml]
      exact ho
    · apply Bump.one hc (rotate_apart _ _ _ _ _ _)
      rw [rotate_third]
      exact h.absent
    · exact fun _ ↦ rotate_other haj hal ham
  let Z := turn U s l a
  have hZ : Layout c Z := turn_layout hU _ _ _
  have hz (k : ι) (hkl : k ≠ l) (hka : k ≠ a) (r : ι) : Z r k = U r k :=
    turn_other hkl hka
  have hrow (r : ι) (hne : r ≠ s) (k : ι) : Z r k = U r k := turn_row hne
  have hot (r : ι) : U r a = Y r a := rotate_other haj hal ham
  have hv' : Z i j = Y i l := (hz j hlj.symm haj.symm i).trans hv
  have ha : Z s a = Y s l := (turn_right _ _ _ _).trans (rotate_apart _ _ _ _ _ _ s hsi)
  have hl : Z s l = Y s a := (turn_left _ _ _ _).trans (hot _)
  refine ⟨Z,hZ,turn_fixes hf hsl hsa,?_,?_,hv',?_,?_,Or.inr ⟨hsa,?_⟩⟩
  · intro k hk r
    exact (hz k (fun e ↦ hk (Or.inr (Or.inl e)))
      (fun e ↦ hk (Or.inr (Or.inr (Or.inr e)))) r).trans (hsame _ hk _)
  · exact fun r hri ↦ (hz _ hlj.symm haj.symm r).trans (rotate_apart _ _ _ _ _ _ r hri)
  · refine Bump.two hc (fun r hri hrs ↦
      (hrow r hrs _).trans (rotate_apart _ _ _ _ _ _ r hri)) ?_ ?_
    · rw [hrow i hsi.symm,hw]
      exact he
    · rw [hl]
      exact ho
  · refine Bump.one hc (fun r hri ↦
      (hz _ hml ham.symm r).trans (rotate_apart _ _ _ _ _ _ r hri)) ?_ _
    rw [hz _ hml ham.symm,hu]
    exact h.absent
  · refine Bump.one hc (fun r hrs ↦ (hrow r hrs _).trans (hot r)) ?_ _
    rw [ha]
    exact ho'

namespace Move

lemma clean (h : Move c p P Y Z j i l m a s) (hc : Clean p Y)
    (ho : p (Y i l) ∉ seen p Y j) : Clean p Z := by
  intro k
  by_cases hj : k = j
  · subst k
    exact hc.replace h.apart (by rw [h.value]; exact ho)
  by_cases hl : k = l
  · subst k
    exact h.first.clean
  by_cases hm : k = m
  · subst k
    exact h.second.clean
  by_cases ha : k = a
  · subst k
    exact h.third.elim hc.same (fun h' ↦ h'.2.clean)
  exact hc.same (h.same _ (by simp [hj,hl,hm,ha]))

lemma score_eq [Fintype ι] (h : Move c p P Y Z j i l m a s)
    (hlj : l ≠ j) (hmj : m ≠ j) (hml : m ≠ l)
    (haj : a ≠ j) (hal : a ≠ l) (ham : a ≠ m) :
    Pivot.score M Z + rk M (col Y j) + rk M (col Y l) + rk M (col Y m) + rk M (col Y a) =
    Pivot.score M Y + rk M (col Z j) + rk M (col Z l) + rk M (col Z m) + rk M (col Z a) := by
  let f (U V : ι → ι → α) (k : ι) := rk M (col U k) +
    (if j = k then rk M (col V j) else 0) + (if l = k then rk M (col V l) else 0) +
    (if m = k then rk M (col V m) else 0) + (if a = k then rk M (col V a) else 0)
  have he (k : ι) : f Z Y k = f Y Z k := by
    by_cases hk : k ∈ ({j,l,m,a} : Set ι)
    · rcases hk with rfl|rfl|rfl|hx
      · simp [f,hlj,hmj,haj,Nat.add_comm]
      · simp [f,hlj.symm,hml,hal,Nat.add_comm]
      · simp [f,hmj.symm,hml.symm,ham,Nat.add_comm]
      · rw [show k = a from hx]
        simp [f,haj.symm,hal.symm,ham.symm,Nat.add_comm]
    have hx := same_col (h.same k hk)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hk
    simp [f,hx,Ne.symm hk.1,Ne.symm hk.2.1,Ne.symm hk.2.2.1,Ne.symm hk.2.2.2]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ ↦ he k)
  simpa only [f,Pivot.score,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true] using hs

end Move

end Rota.Girth.Route
