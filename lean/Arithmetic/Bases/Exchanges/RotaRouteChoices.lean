import Arithmetic.Bases.Exchanges.RotaRouteCount
import Arithmetic.Bases.Arrays.RotaLift

/-! # Fresh choices for a two-stage route -/

noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H W : Set α} {x y z : α}

structure Choice (p : α → β) (P : ι → ι → Prop) (X : ι → ι → α)
    (j i l m s a : ι) : Prop where
  free : ¬ P i m
  absent : p (X i j) ∉ seen p X m
  route : p (X i m) ∉ seen p X l ∨
    (s ≠ i ∧ ¬ P s l ∧ ¬ P s a ∧ p (X i m) = p (X s l) ∧
      p (X s a) ∉ seen p X l ∧ p (X s l) ∉ seen p X a)

structure Choices (p : α → β) (P : ι → ι → Prop) (X : ι → ι → α)
    (n : ℕ) (j i l : ι) (U : Set ι) (f : ι → ι) (V : ι → Set ι) : Prop where
  many : n ≤ 4 * U.ncard
  inj : Set.InjOn f U
  other : ∀ m ∈ U, m ≠ j ∧ m ≠ l
  many' : ∀ m ∈ U, n ≤ 4 * (V m).ncard
  other' : ∀ m ∈ U, ∀ a ∈ V m, a ≠ j ∧ a ≠ l ∧ a ≠ m
  choice : ∀ m ∈ U, ∀ a ∈ V m, Choice p P X j i l m (f m) a

variable [Fintype α] [Fintype ι]
namespace Data

variable (h : Data M c p P n d μ W)
include h

private lemma first_many (hX : Layout c X) (i j l : ι)
    {U : Set ι} (hu : n ≤ 2*U.ncard) (a : ι) :
    ∃ V ⊆ U, n ≤ 4*V.ncard ∧ ∀ m ∈ V, m ≠ j ∧ m ≠ l ∧ m ≠ a ∧
      ¬ P i m ∧ p (X i j) ∉ seen p X m := by
  let A := {m | P i m} ∪ {m | p (X i j) ∈ seen p X m} ∪ {j,l,a}
  have hA : A.ncard ≤ 2*d + μ + 3 :=
    union_bound (union_bound (h.rigid i) (h.clash hX _))
      ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
        ((Set.ncard_insert_le _ _).trans (by simp)) _))
  refine ⟨U \ A,Set.diff_subset,?_,?_⟩
  · have := Set.ncard_le_ncard_diff_add_ncard U A
    have := h.huge
    have := h.low
    have := h.large
    omega
  · intro m hm
    have hn := hm.2
    simp only [A,Set.mem_union,Set.mem_setOf_eq,Set.mem_insert_iff,
      Set.mem_singleton_iff,not_or] at hn
    exact ⟨hn.2.1,hn.2.2.1,hn.2.2.2,hn.1.1,hn.1.2⟩

/-- The same choices apply to the first cleaning step by taking `j=l`. -/
theorem choices (hX : Layout c X) (j i l : ι) :
    ∃ U f V, Choices p P X n j i l U f V := by
  let I := {m | p (X i m) ∈ seen p X l}
  have hex (m : I) : ∃ s, p (X i m) = p (X s l) := by
    obtain ⟨s,he⟩ := m.property
    exact ⟨s,he.symm⟩
  choose g hg using hex
  have hi : Function.Injective g := by
    intro m m' he
    exact Subtype.ext (h.row_inj hX i ((hg m).trans ((congrArg (fun k ↦ p (X k l)) he).trans
      (hg m').symm)))
  obtain ⟨f,hf⟩ := Rota.complete_row rfl (Subtype.val : I → ι) g Subtype.val_injective hi
  let B := {i} ∪ {s | P s l} ∪ {s | 2*(emptySlots p X s l).ncard < n}
  let A := {m | P i m} ∪ {m | p (X i j) ∈ seen p X m} ∪ {j,l}
  let U := (A ∪ f ⁻¹' B)ᶜ
  have hU : n ≤ 4*U.ncard := by
    have hB : B.ncard ≤ 1 + 2*d + 2*μ := union_bound
      (union_bound (Set.ncard_singleton _).le (h.freeze l)) (h.full_rows hX l)
    have hA : A.ncard ≤ 2*d + μ + 2 := union_bound
      (union_bound (h.rigid i) (h.clash hX _)) ((Set.ncard_insert_le _ _).trans (by simp))
    have hD : (f ⁻¹' B).ncard ≤ 1 + 2*d + 2*μ :=
      (Set.ncard_le_ncard_of_injOn f (fun _ hx ↦ hx) f.injective.injOn).trans hB
    have he := union_bound hA hD
    have hc := Set.ncard_add_ncard_compl (A ∪ f ⁻¹' B)
    rw [Nat.card_eq_fintype_card,h.rows] at hc
    change (A ∪ f ⁻¹' B).ncard + U.ncard = n at hc
    have := h.huge
    have := h.large
    have := h.low
    omega
  have hop (m : ι) (hm : m ∈ U) :
      m ≠ j ∧ m ≠ l ∧ ¬ P i m ∧ p (X i j) ∉ seen p X m ∧
      f m ≠ i ∧ ¬ P (f m) l ∧ n ≤ 2*(emptySlots p X (f m) l).ncard := by
    have h₁ : m ∉ A := fun h ↦ hm (Or.inl h)
    have h₂ : f m ∉ B := fun h ↦ hm (Or.inr h)
    simp only [A,B,Set.mem_union,Set.mem_setOf_eq,Set.mem_insert_iff,
      Set.mem_singleton_iff,not_or,not_lt] at h₁ h₂
    exact ⟨h₁.2.1,h₁.2.2,h₁.1.1,h₁.1.2,h₂.1.1,h₂.1.2,h₂.2⟩
  choose! V hsub hv hv' using fun m hm ↦
    h.first_many hX (f m) l j (hop m hm).2.2.2.2.2.2 m
  refine ⟨U,f,V,⟨hU,f.injective.injOn,
    fun m hm ↦ ⟨(hop m hm).1,(hop m hm).2.1⟩,hv,?_,?_⟩⟩
  · intro m hm a ha
    obtain ⟨hl,hj,hm',_⟩ := hv' _ hm _ ha
    exact ⟨hj,hl,hm'⟩
  · intro m hm a ha
    obtain ⟨_,_,hp,hx,hs,hf',_⟩ := hop m hm
    obtain ⟨_,_,_,hp',ho⟩ := hv' _ hm _ ha
    by_cases he : m ∈ I
    · have heq : p (X i m) = p (X (f m) l) := by
        exact (hg ⟨m,he⟩).trans (congrArg (fun k ↦ p (X k l)) (hf ⟨m,he⟩).symm)
      exact ⟨hp,hx,Or.inr ⟨hs,hf',hp',heq,hsub _ hm ha,ho⟩⟩
    exact ⟨hp,hx,Or.inl he⟩

end Data

end Rota.Girth.Route
