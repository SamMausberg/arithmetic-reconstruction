import Arithmetic.Bases.Prefix.DeltaArrange

/-! Every schedule passing the two tests continues to pass them in an
    arbitrary rank-preserving extension. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α β : Type*} {R : Rank α} {Q : Rank β} {B Z : Set α}
  {n : ℕ} {t : ZMod n → α} {f : α → α} {σ : α → β}

def remap (σ : α → β) (f : α → α) : β → β := extend σ (σ ∘ f) id

lemma remap_apply (h : Injective σ) (f : α → α) (x : α) :
    remap σ f (σ x) = σ (f x) := h.extend_apply _ _ _

lemma remap_bijOn (h : Injective σ) (hf : BijOn f B Z) :
    BijOn (remap σ f) (σ '' B) (σ '' Z) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨f x,hf.mapsTo hx,(remap_apply h _ _).symm⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [remap_apply h,remap_apply h] at he
    exact congrArg σ (hf.injOn hx hy (h he))
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hf.surjOn hz
    exact ⟨σ x,mem_image_of_mem _ hx,remap_apply h _ _⟩

lemma image_column (h : Injective σ) (i : ZMod n) :
    σ '' prefColumn B t f i = prefColumn (σ '' B) (σ ∘ t) (remap σ f) i := by
  simp only [prefColumn,window,comp_apply,image_insert_eq,image_diff h,image_singleton,
    remap_apply h]

structure Rank.Realized (R : Rank α) (Q : Rank β) (σ : α → β) : Prop where
  inj : Injective σ
  eq : ∀ A, Q (σ '' A) = R A

namespace Rank.Realized
variable (h : R.Realized Q σ)
include h

lemma over (A D : Set α) : Q.over (σ '' A) (σ '' D) = R.over A D := by
  have he := Q.over_add (σ '' A) (σ '' D)
  rw [← image_union,h.eq,h.eq] at he
  exact Nat.add_right_cancel (he.trans (R.over_add A D).symm)

lemma hits (x i : α) : Q.Hits (σ '' B) (σ x) (σ i) ↔ R.Hits B x i := by
  have he := h.over (B \ {i}) {x}
  rw [image_diff h.inj,image_singleton,image_singleton] at he
  rw [hits_iff,hits_iff,he]

lemma good (i j k : α) :
    Q.Good (σ '' B) (remap σ f) (σ i) (σ j) (σ k) ↔ R.Good B f i j k := by
  have he := h.over (B \ {j,k}) {f i,f j}
  rw [image_diff h.inj,image_pair,image_pair] at he
  simp only [Good,Clear,remap_apply h.inj,h.hits,he]

lemma matched (hf : Matched R B Z f) : Matched Q (σ '' B) (σ '' Z) (remap σ f) := by
  refine ⟨remap_bijOn h.inj hf.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [remap_apply h.inj]
  exact (h.hits _ _).mpr (hf.2 _ hx)

lemma tests (hg : Tests R B t f) : Tests Q (σ '' B) (σ ∘ t) (remap σ f) := by
  obtain ⟨i,j,hi,hj,hd⟩ := hg.separated
  refine ⟨⟨i,j,(h.good _ _ _).mpr hi,(h.good _ _ _).mpr hj,hd⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨k,hk,hk'⟩ := hg.avoids x hx
  refine ⟨k,(h.good _ _ _).mpr hk,?_⟩
  simpa only [window,comp_apply,mem_insert_iff,mem_singleton_iff,h.inj.eq_iff] using hk'

theorem aggregate [Finite β] [NeZero n] (h₅ : 5 ≤ n) (hb : Q.Base (σ '' B))
    (ht : BijOn t univ B) (hf : Matched R B Z f) (hg : Tests R B t f) (S : Set β) :
    2 * Q S ≤ ∑ i, Q.over (σ '' prefColumn B t f i) S := by
  simp_rw [image_column h.inj]
  exact (h.tests hg).aggregate h₅ hb (h.inj.injOn.bijOn_image.comp ht) (h.matched hf) S

end Rank.Realized
end Rota.Delta
