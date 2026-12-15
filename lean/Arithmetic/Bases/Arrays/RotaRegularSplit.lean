import Arithmetic.Bases.Arrays.RotaRegularColor

/-!
# Splitting a multiple of the degree into vertices of that degree
-/
noncomputable section
namespace Rota.Regular
open Classical Set

variable {A B G : Type*}

theorem sum_card [Finite A] [Finite B] (p : A ⊕ B → Prop) :
    {e | p e}.ncard = {x | p (.inl x)}.ncard + {x | p (.inr x)}.ncard := by
  let s : Set A := {x | p (.inl x)}
  let u : Set B := {x | p (.inr x)}
  have h : {e | p e} = (Sum.inl '' s) ∪ (Sum.inr '' u) := by
    ext e
    cases e <;> simp [s,u]
  have hd : Disjoint (Sum.inl '' s) (Sum.inr '' u) := by
    rw [disjoint_left]
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,h⟩
    cases h
  rw [h,ncard_union_eq hd,ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective]

theorem sigma_card (V : G → Type*) (g : G) :
    {u : Sigma V | u.fst = g}.ncard = Nat.card (V g) := by
  let mk : V g → Sigma V := Sigma.mk g
  have h : {u : Sigma V | u.fst = g} = Set.range mk := by
    ext u
    obtain ⟨i,v⟩ := u
    constructor
    · intro hi
      change i = g at hi
      subst i
      exact ⟨v,rfl⟩
    · rintro ⟨x,h⟩
      exact (congrArg Sigma.fst h).symm
  rw [h,ncard_range_of_injective]
  intro x y hxy
  exact eq_of_heq (Sigma.mk.inj hxy).2

theorem split [Finite A] (f : A → G) (m : G → ℕ) (t : ℕ)
    (hf : ∀ g, {x | f x = g}.ncard = m g * t) :
    ∃ d : A → Σ g, Fin (m g), (∀ x, (d x).fst = f x) ∧ (∀ u, {x | d x = u}.ncard = t) := by
  letI := Fintype.ofFinite A
  have h (g : G) : Fintype.card {x // f x = g} = Fintype.card (Fin (m g) × Fin t) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← hf g,← Nat.card_eq_fintype_card,
      ← Nat.card_coe_set_eq]
    rfl
  let e (g : G) := Fintype.equivOfCardEq (h g)
  let d (x : A) : Σ g, Fin (m g) := ⟨f x,(e (f x) ⟨x,rfl⟩).1⟩
  have hd (g : G) (x : {x // f x = g}) :
      d x.val = ⟨g,(e g x).1⟩ := by
    obtain ⟨x,hx⟩ := x
    subst g
    rfl
  refine ⟨d,fun x => rfl,?_⟩
  rintro ⟨g,i⟩
  let u (j : Fin t) := ((e g).symm (i,j)).val
  have hu : Function.Injective u := by
    intro j k h
    exact (Prod.mk.inj ((e g).symm.injective
      (Subtype.ext h : (e g).symm (i,j) = (e g).symm (i,k)))).2
  have hset : {x | d x = ⟨g,i⟩} = range u := by
    ext x
    constructor
    · intro hx
      have hfx : f x = g := congrArg Sigma.fst (show d x = ⟨g,i⟩ from hx)
      let z : {x // f x = g} := ⟨x,hfx⟩
      have hi : (e g z).1 = i := eq_of_heq (Sigma.mk.inj ((hd g z).symm.trans hx)).2
      refine ⟨(e g z).2,?_⟩
      unfold u
      rw [← hi, Prod.mk.eta, Equiv.symm_apply_apply]
    · rintro ⟨j,rfl⟩
      change d ((e g).symm (i,j)).val = ⟨g,i⟩
      rw [hd,Equiv.apply_symm_apply]
  rw [hset,ncard_range_of_injective hu,Nat.card_fin]

end Rota.Regular
