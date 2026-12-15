import Arithmetic.Bases.Layers.DeltaLayerPair

/-! Local balancing and the strong Hall condition on each deficient group. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

def quota {γ : Type*} (r : γ → ℕ) (t s : γ) : ℕ :=
  if s = t then r s - 1 else r s

structure Local {α ι γ : Type*} (u : α → γ) (r : γ → ℕ) (t : γ)
    (B : ι → Set α) (A : ι → Fin (r t) → α) : Prop where
  proper : Proper B A
  count : ∀ j s, (slice u A s j).ncard = quota r t s

def Rare {α ι γ : Type*} (u : α → γ) (r : γ → ℕ) (t : γ) (B : ι → Set α) :=
  ∀ x, u x = t → {i | x ∈ B i}.ncard < r t

variable {α γ ι : Type*} [Fintype ι] {u : α → γ} {r : γ → ℕ} {t : γ}
    {B : ι → Set α} {A : ι → Fin (r t) → α} {I : Set (Fin (r t))} {j : Fin (r t)}

lemma Local.normal (hA : Local u r t B A) : Normal (slice u A t) := by
  intro j
  refine ⟨(finite_range _).subset part_sub,?_⟩
  have := j.isLt
  rw [hA.count,quota,if_pos rfl]
  omega

lemma Local.no_common (hA : Local u r t B A) (hn : 0 < r t) (hB : Rare u r t B) :
    ¬ ∃ x, ∀ j, x ∈ slice u A t j := by
  rintro ⟨x,hx⟩
  choose f hf using fun j ↦ mem_range.mp (hx j).1
  have hi : Injective f := by
    intro j k he
    have hh : A (f j) j = A (f k) k := (hf j).trans (hf k).symm
    rw [he] at hh
    exact hA.proper.inj _ hh
  have hh := hB x (hx ⟨0,hn⟩).2
  have ht : range f ⊆ {i | x ∈ B i} := by
    rintro _ ⟨j,rfl⟩
    exact (show A (f j) j = x from hf j) ▸ hA.proper.mem _ _
  have h := ncard_le_ncard ht
  rw [ncard_range_of_injective hi,Nat.card_fin] at h
  omega

variable [Fintype γ]

lemma Local.grow (hr : 0 < r t) (hB : Rare u r t B) (hA : Local u r t B A)
    (hi : Good (slice u A t) I) (hj : j ∉ I)
    (hmax : ∀ l ∉ I, ¬ Good (slice u A t) (insert l I)) :
    ∃ A' : ι → Fin (r t) → α, Local u r t B A' ∧ Good (slice u A' t) (insert j I) := by
  have hv := hA.normal
  have hh := fun l hl ↦ blocked hv hi (hmax l hl)
  obtain ⟨P,hp,hs⟩ := hh j hj
  obtain ⟨l,hl,hp'⟩ := other hh (hA.no_common hr hB) hj hp
  obtain ⟨Q,hq,hl'⟩ := hv.block hl
  have hn : P ≠ Q := fun e ↦ hp' (e.symm ▸ hl')
  have ht : core (slice u A t) Q ⊆ slice u A t l := core_sub hl'
  have hs' : ¬ core (slice u A t) P ⊆ slice u A t l := fun h ↦
    hn (hp.unique hq hv hi (hv l).1 (by have := (hv l).2; omega) h ht)
  have ht' : ¬ core (slice u A t) Q ⊆ slice u A t j := fun h ↦
    hn (hp.unique hq hv hi (hv j).1 (by have := (hv j).2; omega) hs h)
  have he s := (hA.count j s).trans (hA.count l s).symm
  obtain ⟨A',hA',hc,h₁,h₂,h₃,h₄⟩ := Layer.pair hA.proper he hs ht hs' ht'
  have hz : Local u r t B A' := ⟨hA',fun _ _ ↦ (hc _ _).trans (hA.count _ _)⟩
  exact ⟨A',hz,augment hv hz.normal hi hp hq hp' (ne_of_mem_of_not_mem hl hj)
    hs h₁ h₂ h₃ h₄⟩

theorem Local.improve (hr : 0 < r t) (hB : Rare u r t B) (hA : Local u r t B A) :
    ∃ A' : ι → Fin (r t) → α, Local u r t B A' ∧ Good (slice u A' t) univ := by
  let U := {I : Set (Fin (r t)) |
    ∃ A' : ι → Fin (r t) → α, Local u r t B A' ∧ Good (slice u A' t) I}
  have h₀ : ∅ ∈ U := by
    refine ⟨A,hA,?_⟩
    rintro J hJ ⟨j,hj⟩
    exact (notMem_empty j (hJ hj)).elim
  obtain ⟨I,⟨A',hA',hi⟩,hm⟩ := (Set.toFinite U).exists_maximal ⟨∅,h₀⟩
  have hb (j : Fin (r t)) (hj : j ∉ I) : ¬ ∃ A'' : ι → Fin (r t) → α, Local u r t B A'' ∧
      Good (slice u A'' t) (insert j I) :=
    fun h ↦ hj ((show insert j I ⊆ I from hm h (subset_insert _ _)) (mem_insert _ _))
  have he : I = univ := eq_univ_of_forall fun j ↦ by_contra fun hj ↦
    hb j hj (hA'.grow hr hB hi hj (fun l hl h ↦ hb l hl ⟨A',hA',h⟩))
  exact ⟨A',hA',he ▸ hi⟩

end Rota.Delta.Layer
