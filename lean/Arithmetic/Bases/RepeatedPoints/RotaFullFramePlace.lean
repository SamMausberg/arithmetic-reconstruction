import Arithmetic.Bases.RepeatedPoints.RotaFullFrameWidth

/-!
# Moving the prescribed labels

The permutation of each row is supported on the union of its original
and prescribed positions. This keeps the number of changes per column
under control.
-/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Freeze
open Balance

lemma place_row {α β : Type*} [Finite β] {T Q : Set β} {g : β → α}
    (hQ : Q ⊆ T) (hg : InjOn g Q) {Y : α → β} (hy : Injective Y) (ht : range Y = T) :
    ∃ X : α → β, Injective X ∧ range X = T ∧ (∀ x ∈ Q, X (g x) = x) ∧
      ∀ c, Y c ∉ Q → c ∉ g '' Q → X c = Y c := by
  induction Q, Set.toFinite Q using Set.Finite.induction_on generalizing Y with
  | empty => exact ⟨Y,hy,ht,by simp,by simp⟩
  | @insert x Q hx _ ih =>
    obtain ⟨k,hk⟩ := ht.symm.subset (hQ (mem_insert _ _))
    let p := Equiv.swap (g x) k
    let Z := Y ∘ p
    have hz : Injective Z := hy.comp p.injective
    have hz' : range Z = T := (p.surjective.range_comp _).trans ht
    have h₀ : Z (g x) = x := by simp [Z,p,hk]
    obtain ⟨X,hi,he,hf,hs⟩ := ih ((subset_insert _ _).trans hQ)
      (hg.mono (subset_insert _ _)) hz hz'
    refine ⟨X,hi,he,?_,?_⟩
    · intro y h
      rcases h with rfl|h
      · rw [hs _ (by rwa [h₀]) _,h₀]
        rintro ⟨y,hy,he⟩
        exact hx ((hg (mem_insert_of_mem _ hy) (mem_insert _ _) he) ▸ hy)
      exact hf _ h
    intro c hc hc'
    have he₁ : c ≠ g x := fun h ↦ hc' ⟨x,mem_insert _ _,h.symm⟩
    have he₂ : c ≠ k := by
      rintro rfl
      exact hc (Or.inl hk)
    have h₁ : Z c = Y c := by simp [Z,p,Equiv.swap_apply_of_ne_of_ne he₁ he₂]
    exact (hs _ (h₁.symm ▸ fun h ↦ hc (Or.inr h))
      (fun h ↦ hc' (image_mono (subset_insert _ _) h))).trans h₁

namespace Board
variable {β ι : Type*} [Fintype β] [Fintype ι] (D : Board β ι)

structure Writes (g : ι → β → Fin D.b) (X : D.Layout) : Prop where
  rows : Arranged D.T X
  assigned : ∀ i, ∀ x ∈ D.Q i, X i (g i x) = x

variable {D} {g : ι → β → Fin D.b} {X Y : D.Layout}

lemma Writes.index (h : D.Writes g X) {i : ι} {c : Fin D.b} (hx : X i c ∈ D.Q i) :
    g i (X i c) = c :=
  (h.rows i).1 (h.assigned i _ hx)

lemma Plan.injective (hg : D.Plan g) (h : D.Writes g X) (c : Fin D.b) :
    InjOn (col X c) (D.slots X c) := by
  intro i hi k hk he
  change X i c = X k c at he
  change X k c ∈ D.Q k at hk
  refine hg.unique i k (X i c) hi (he.symm ▸ hk) ?_
  rw [h.index hi,he,h.index hk]

lemma Writes.image (h : D.Writes g X) (c : Fin D.b) :
    col X c '' D.slots X c = D.points g c := by
  apply Subset.antisymm
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,hi,h.index hi⟩
  rintro x ⟨i,hi,rfl⟩
  have he := h.assigned i x hi
  exact ⟨i,show X i (g i x) ∈ D.Q i by rwa [he],he⟩

lemma Plan.slot_bound (hg : D.Plan g) (h : D.Writes g X) (c : Fin D.b) :
    (D.slots X c).ncard ≤ D.r := by
  rw [← ncard_image_of_injOn (hg.injective h c),h.image]
  exact hg.few _

lemma Plan.spans (hg : D.Plan g) (h : D.Writes g X) (c : Fin D.b) :
    D.M.closure (D.F ∪ col X c '' D.Aᶜ) = univ := by
  have hh : D.slots X c ⊆ D.Aᶜ := (slots_sub _ _).trans
    (fun _ hj ha ↦ disjoint_left.mp D.ok.separate ha hj)
  apply Subset.antisymm (subset_univ _)
  have hs := D.M.closure_mono (union_subset_union_right D.F (image_mono
    (f := col X c) hh))
  rwa [h.image,hg.cover] at hs

lemma Plan.place (hg : D.Plan g) (hy : D.Painted Y) :
    ∃ X : D.Layout, D.Writes g X ∧
      ∀ c, EqOn (col X c) (col Y c) (D.slots X c ∪ D.slots Y c)ᶜ := by
  choose X hi ht hf hs using fun i ↦
    place_row (D.Q_subset i) (hg.row i) (hy.rows i).1 (hy.rows i).2
  refine ⟨X,⟨fun i ↦ ⟨hi i,ht i⟩,hf⟩,?_⟩
  intro c i hm
  refine hs i c (fun h ↦ hm (Or.inr h)) ?_
  rintro ⟨x,hx,rfl⟩
  exact hm (Or.inl (show X i (g i x) ∈ D.Q i by rwa [hf i x hx]))

end Board
end Rota.Full.Freeze
