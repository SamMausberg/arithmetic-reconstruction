import Arithmetic.Bases.Arrays.RotaRegularMatch

/-! Factorization into perfect matchings, keeping all edge labels. -/
noncomputable section
namespace Rota.Regular
open Set Classical
variable {E A B : Type*} [Finite E] [Finite A] [Finite B]
  {S T : Set E} {l : E → A} {r : E → B} {t : ℕ}

omit [Finite A] in
lemma subtract (h : T ⊆ S) (hl : ∀ a, (part S l a).ncard = t+1)
    (ht : ∀ a, (part T l a).ncard = 1) (a : A) :
    (part (S \ T) l a).ncard = t := by
  have h' : part T l a ⊆ part S l a := by rintro e ⟨he,h'⟩; exact ⟨h he,h'⟩
  have hq := ncard_diff_add_ncard_of_subset h'
  rw [ht a,hl a] at hq
  have hs : part (S \ T) l a = part S l a \ part T l a := by
    ext x
    simp only [part,mem_setOf_eq,mem_diff]
    tauto
  rw [hs]
  omega

omit [Finite E] [Finite A] in
lemma change (hmatch : ∀ a, (part T l a).ncard = 1)
    (f : E → ℕ) (hb : ∀ x ∈ S \ T, f x < t)
    (hf : ∀ a, InjOn f (part (S \ T) l a)) (a : A) :
    InjOn (fun e => if e ∈ T then t else f e) (part S l a) := by
  rintro e ⟨hes,he⟩ e' ⟨hes',he'⟩ h
  by_cases hm : e ∈ T
  · by_cases hm' : e' ∈ T
    · obtain ⟨x,hx⟩ := ncard_eq_one.mp (hmatch a)
      have h₁ : e ∈ part T l a := ⟨hm,he⟩
      have h₂ : e' ∈ part T l a := ⟨hm',he'⟩
      rw [hx,mem_singleton_iff] at h₁ h₂
      exact h₁.trans h₂.symm
    · simp only [if_pos hm,if_neg hm'] at h
      exact ((hb e' ⟨hes',hm'⟩).ne h.symm).elim
  · by_cases hm' : e' ∈ T
    · simp only [if_neg hm,if_pos hm'] at h
      exact ((hb e ⟨hes,hm⟩).ne h).elim
    · simp only [if_neg hm,if_neg hm'] at h
      exact hf a ⟨⟨hes,hm⟩,he⟩ ⟨⟨hes',hm'⟩,he'⟩ h

lemma factor (hl : ∀ a, (part S l a).ncard = t)
    (hr : ∀ b, (part S r b).ncard = t) :
    ∃ f : E → ℕ, (∀ x ∈ S, f x < t) ∧
      (∀ a, InjOn f (part S l a)) ∧ (∀ b, InjOn f (part S r b)) := by
  induction t generalizing S with
  | zero =>
    have h (e : E) (hs : e ∈ S) : False := by
      have hm : e ∈ part S l (l e) := ⟨hs,rfl⟩
      rw [(ncard_eq_zero (Set.toFinite _)).mp (hl (l e))] at hm
      exact hm
    exact ⟨fun _ => 0, fun e he => (h e he).elim,
      fun _ e he => (h e he.1).elim,fun _ e he => (h e he.1).elim⟩
  | succ t ih =>
    obtain ⟨T,hT,hL,hR⟩ := perfect (Nat.succ_pos _) hl hr
    obtain ⟨f,hb,hf,hg⟩ := ih (subtract hT hl hL) (subtract hT hr hR)
    refine ⟨fun e => if e ∈ T then t else f e, ?_,change hL f hb hf,change hR f hb hg⟩
    intro e he
    change (if e ∈ T then t else f e) < t + 1
    split
    · exact Nat.lt_succ_self _
    · rename_i hm
      exact (hb e ⟨he,hm⟩).trans (Nat.lt_succ_self _)

omit [Finite E] in
lemma bij_fin {s : Set E} (f : E → Fin t) (h : InjOn f s) (hs : s.ncard = t) :
    BijOn f s Set.univ := by
  have h' : f '' s = univ := by
    refine eq_of_subset_of_ncard_le (subset_univ _) ?_
    rw [ncard_univ,Nat.card_fin,ncard_image_of_injOn h,hs]
  exact h' ▸ h.bijOn_image

lemma edge_color (hl : ∀ a, {e | l e = a}.ncard = t)
    (hr : ∀ b, {e | r e = b}.ncard = t) :
    ∃ f : E → Fin t, (∀ a, BijOn f {e | l e = a} univ) ∧
      (∀ b, BijOn f {e | r e = b} univ) := by
  have h₁ (a : A) : (part Set.univ l a).ncard = t := by simpa [part] using hl a
  have h₂ (b : B) : (part Set.univ r b).ncard = t := by simpa [part] using hr b
  obtain ⟨f,hb,hf,hg⟩ := factor h₁ h₂
  let g (e : E) : Fin t := ⟨f e,hb e trivial⟩
  refine ⟨g, fun a => bij_fin _ ?_ (hl a), fun b => bij_fin _ ?_ (hr b)⟩
  · intro e he e' he' h
    exact hf a ⟨trivial,he⟩ ⟨trivial,he'⟩ (congrArg Fin.val h)
  · intro e he e' he' h
    exact hg b ⟨trivial,he⟩ ⟨trivial,he'⟩ (congrArg Fin.val h)

end Rota.Regular
