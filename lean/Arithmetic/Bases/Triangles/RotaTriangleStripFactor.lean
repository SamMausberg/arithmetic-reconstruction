import Arithmetic.Bases.Triangles.RotaTriangleStripDef

/-! # Factoring the edge permutation into two involutions

The left involution can be required to fix any prescribed index. In the
induction this lets a transposition commute with the preceding factor.
-/

noncomputable section
open scoped Classical
namespace Rota.Triangle.Strip

variable {I : Type*}

private lemma swap_after {f : Equiv.Perm I} (hf : Function.Involutive f)
    {i j : I} (hi : f i = i) (hj : f j = j) :
    Function.Involutive (f.trans (Equiv.swap i j)) := by
  intro x
  simp only [Equiv.trans_apply]
  by_cases hxi : x = i
  · subst x; rw [hi, Equiv.swap_apply_left, hj, Equiv.swap_apply_right]
  by_cases hxj : x = j
  · subst x; rw [hj, Equiv.swap_apply_right, hi, Equiv.swap_apply_left]
  have hfi : f x ≠ i := fun h => hxi (f.injective (h.trans hi.symm))
  have hfj : f x ≠ j := fun h => hxj (f.injective (h.trans hj.symm))
  rw [Equiv.swap_apply_of_ne_of_ne hfi hfj, hf, Equiv.swap_apply_of_ne_of_ne hxi hxj]

variable [Fintype I]

private lemma factor_fix (σ : Equiv.Perm I) (p : I) :
    ∃ u v : Equiv.Perm I, Function.Involutive u ∧ Function.Involutive v ∧
      (∀ x, u (v x) = σ x) ∧ (∀ x, σ x = x → u x = x) ∧ u p = p := by
  generalize hn : {x | σ x ≠ x}.ncard = n
  induction n using Nat.strong_induction_on generalizing σ p with
  | h n ih =>
    by_cases hσ : ∀ x, σ x = x
    · exact ⟨Equiv.refl I, Equiv.refl I, fun _ => rfl, fun _ => rfl,
        fun x => (hσ x).symm, fun _ _ => rfl, rfl⟩
    have hmove : ∃ i, σ i ≠ i ∧ (p = i ∨ σ p = p) := by
      by_cases hp : σ p = p
      · obtain ⟨i,hi⟩ := not_forall.mp hσ
        exact ⟨i,hi,Or.inr hp⟩
      · exact ⟨p,hp,Or.inl rfl⟩
    obtain ⟨i,hi,hp⟩ := hmove
    let j := σ i
    let s := Equiv.swap i j
    let τ := σ.trans s
    have hti : τ i = i := Equiv.swap_apply_right _ _
    have ht (x : I) (hx : σ x = x) : τ x = x := by
      have hxi : x ≠ i := by rintro rfl; exact hi hx
      have hxj : x ≠ j := fun h => hxi (σ.injective (hx.trans h))
      change Equiv.swap i j (σ x) = x
      rw [hx, Equiv.swap_apply_of_ne_of_ne hxi hxj]
    have htlt : {x | τ x ≠ x}.ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard ⟨fun x hx hy => hx (ht x hy), fun sub => (sub hi) hti⟩
    obtain ⟨a,b,ha,hb,hab,hfix,haj⟩ := ih _ htlt τ j rfl
    have hbfix (x : I) (hx : τ x = x) : b x = x :=
      a.injective (((hab x).trans hx).trans (hfix x hx).symm)
    let w := a.trans s
    have hw : Function.Involutive w := swap_after ha (hfix i hti) haj
    refine ⟨b,(b.trans w).trans b,hb,?_,?_,fun x hx => hbfix x (ht x hx),?_⟩
    · intro x
      change b (w (b (b (w (b x))))) = x
      rw [hb,hw,hb]
    · intro x
      change b (b (s (a (b x)))) = σ x
      rw [hb,hab]
      exact Equiv.swap_apply_self i j (σ x)
    · rcases hp with rfl|hp
      · exact hbfix _ hti
      · exact hbfix _ (ht _ hp)

lemma factor (σ : Equiv.Perm I) :
    ∃ u v : Equiv.Perm I, Function.Involutive u ∧ Function.Involutive v ∧
      (∀ x, u (v x) = σ x) ∧ (∀ x, σ x = x → u x = x) := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    exact ⟨Equiv.refl I,Equiv.refl I,fun _ => rfl, fun _ => rfl, isEmptyElim, fun _ _ => rfl⟩
  | inr h =>
    obtain ⟨p⟩ := h
    obtain ⟨u,v,hu,hv,huv,hfix,-⟩ := factor_fix σ p
    exact ⟨u,v,hu,hv,huv,hfix⟩

end Rota.Triangle.Strip
