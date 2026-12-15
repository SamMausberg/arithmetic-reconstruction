import Arithmetic.Bases.Prefix.DeltaOmitGrow

/-! Match the two nondeficient parts while fixing all common labels. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

variable {α γ ι : Type*} {n : ℕ} {B : ι → Set α} {A A' : ι → Fin n → α}
    {j l k : Fin n} {i : ι} {D : Set ι} {u : α → γ} {s t : γ}
    {S T F G : Set α} {x y : α}

def part (u : α → γ) (S : Set α) (s : γ) := {x ∈ S | u x = s}

def slice (u : α → γ) (A : ι → Fin n → α) (s : γ) (j : Fin n) :=
  part u (column A j) s

lemma part_sub : part u S s ⊆ S := fun _ h ↦ h.1

lemma part_mono (h : S ⊆ T) : part u S s ⊆ part u T s := fun _ hh ↦ ⟨h hh.1,hh.2⟩

lemma card {β : Type*} {f : α → β} {R : Set β} (h : BijOn f S R) : S.ncard = R.ncard :=
  (ncard_image_of_injOn h.injOn).symm.trans (by rw [h.image_eq])

lemma part_diff_card (hs : S.Finite) (ht : T.Finite)
    (h : (part u S s).ncard = (part u T s).ncard) :
    (part u (S \ T) s).ncard = (part u (T \ S) s).ncard := by
  have hf (S T : Set α) : part u (S \ T) s = part u S s \ part u T s := by
    ext
    simp only [part,mem_setOf_eq,mem_diff]
    tauto
  rw [hf,hf]
  have h₁ := ncard_diff_add_ncard (part u S s) (part u T s)
    (hs.subset part_sub) (ht.subset part_sub)
  have h₂ := ncard_diff_add_ncard (part u T s) (part u S s)
    (ht.subset part_sub) (hs.subset part_sub)
  rw [union_comm] at h₁
  omega

lemma bij_exists (hs : S.Finite) (ht : T.Finite) (h : S.ncard = T.ncard) :
    ∃ e : α → α, BijOn e S T := by
  cases isEmpty_or_nonempty α with
  | inl h =>
    exact ⟨id,fun x ↦ isEmptyElim x,fun x ↦ isEmptyElim x,fun x ↦ isEmptyElim x⟩
  | inr hn =>
    exact hs.exists_bijOn_of_encard_eq (by rw [← hs.cast_ncard_eq,← ht.cast_ncard_eq,h])

structure Align (u : α → γ) (t : γ) (S T : Set α) (e : α → α) : Prop where
  layer : ∀ x ∈ S, u (e x) = u x
  key : ∀ x ∈ S, u x = t → e x = x
  fixed : ∀ x ∈ S, x ∈ T → e x = x
  inj : InjOn e S
  rest : ∀ s ≠ t, e '' (part u S s) = part u T s

lemma align (hs : S.Finite) (ht : T.Finite)
    (h : ∀ s, (part u S s).ncard = (part u T s).ncard) (t : γ) :
    ∃ e, Align u t S T e := by
  choose f hf using fun s ↦ bij_exists
    (hs.diff.subset part_sub) (ht.diff.subset part_sub) (part_diff_card hs ht (h s))
  let e := fun x ↦ if x ∈ T ∨ u x = t then x else f (u x) x
  have hl (x : α) (hx : x ∈ S) : u (e x) = u x := by
    dsimp [e]
    split
    · rfl
    rename_i hn
    exact ((hf (u x)).mapsTo ⟨⟨hx,fun h ↦ hn (.inl h)⟩,rfl⟩).2
  have hi : InjOn e S := by
    intro x hx y hy he
    have hh : u x = u y := (hl x hx).symm.trans ((congrArg u he).trans (hl y hy))
    by_cases hz : u y = t
    · simpa [e,hz,hh] using he
    by_cases ha : x ∈ T <;> by_cases hb : y ∈ T <;> simp [e,ha,hb,hh,hz] at he
    · exact he
    · exact (((hf (u y)).mapsTo ⟨⟨hy,hb⟩,rfl⟩).1.2 (he ▸ hx)).elim
    · exact (((hf (u y)).mapsTo ⟨⟨hx,ha⟩,hh⟩).1.2 (he.symm ▸ hy)).elim
    exact (hf (u y)).injOn ⟨⟨hx,ha⟩,hh⟩ ⟨⟨hy,hb⟩,rfl⟩ he
  refine ⟨e,hl,fun _ _ hx ↦ if_pos (.inr hx),fun _ _ hx ↦ if_pos (.inl hx),hi,?_⟩
  intro s hn
  refine eq_of_subset_of_ncard_le ?_ ?_ (ht.subset part_sub)
  · rintro _ ⟨x,⟨hx,he⟩,rfl⟩
    refine ⟨?_,(hl x hx).trans he⟩
    by_cases h' : x ∈ T
    · simp [e,h']
    rw [show e x = f s x by simp [e,h',he,hn]]
    exact ((hf s).mapsTo ⟨⟨hx,h'⟩,he⟩).1.1
  rw [ncard_image_of_injOn (hi.mono part_sub),h]

end Rota.Delta.Layer
