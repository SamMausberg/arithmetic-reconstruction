import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Preorder.Finite

/-!
# Turning movement into a swap

For a permutation w, a maximal family of disjoint edges {x, w x} meets or
neighbours every moved point. If at least 3m points move, m such edges
suffice. On 4m points their endpoints and the complement have the same
size. This gives the two factors of the bit flip in Lemma 111.1.
-/

namespace Movement
open Finset Equiv

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem disjoint_steps (w : Perm α) (m : ℕ)
    (h : 3 * m ≤ (univ.filter fun a => w a ≠ a).card) :
    ∃ t : Finset α, t.card = m ∧ Disjoint t (t.image w) := by
  classical
  let good : Set (Finset α) := {s | ∀ a ∈ s, w a ∉ s}
  have he : (∅ : Finset α) ∈ good := by simp [good]
  obtain ⟨s,hs,hmax⟩ := (Set.toFinite good).exists_maximal ⟨_,he⟩
  change ∀ a ∈ s, w a ∉ s at hs
  have cover : (univ.filter fun a => w a ≠ a) ⊆ s ∪ s.image w ∪ s.image (w⁻¹ : Perm α) := by
    intro x hx
    have hmove := (mem_filter.mp hx).2
    by_contra hbad
    have hxs : x ∉ s := fun e => hbad (mem_union_left _ (mem_union_left _ e))
    have hnext : w x ∉ s := by
      intro e
      exact hbad (mem_union_right _ (mem_image.mpr ⟨_,e,Perm.inv_apply_self w x⟩))
    have add : insert x s ∈ good := by
      intro a ha
      rcases mem_insert.mp ha with rfl | hmem
      · exact fun e => (mem_insert.mp e).elim hmove hnext
      · intro e
        rcases mem_insert.mp e with eq | h'
        · exact hbad (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a,hmem,eq⟩)))
        · exact hs a hmem h'
    exact hxs (hmax add (subset_insert x s) (mem_insert_self x s))
  have size : m ≤ s.card := by
    have c := (h.trans (card_le_card cover)).trans (card_union_le _ _)
    rw [card_image_of_injective _ (w⁻¹).injective] at c
    have d := card_union_le s (s.image w)
    rw [card_image_of_injective _ w.injective] at d
    omega
  obtain ⟨t,sub,ht⟩ := exists_subset_card_eq size
  refine ⟨t,ht,Finset.disjoint_left.mpr ?_⟩
  intro b hb he'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he'
  exact hs a (sub ha) (sub hb)

private theorem exchange (s : Finset α) (h : 2 * s.card = Fintype.card α) :
    ∃ b : Perm α, ∀ x, b x ∈ s ↔ x ∉ s := by
  let p : α → Prop := fun a => a ∈ s
  have hc : Fintype.card {a // p a} = Fintype.card {a // ¬ p a} := by
    rw [Fintype.card_subtype_compl]
    have eq : Fintype.card {a // p a} = s.card := Fintype.card_coe s
    omega
  let f := Fintype.equivOfCardEq hc
  let g := Equiv.sumCompl p
  let t := (Equiv.sumCongr f f.symm).trans (Equiv.sumComm _ _)
  refine ⟨g.symm.trans (t.trans g), ?_⟩
  intro x
  obtain ⟨a,rfl⟩ := g.surjective x
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  cases a with
  | inl a =>
    change (f a).val ∈ s ↔ a.val ∉ s
    exact iff_of_false (f a).property (not_not.mpr a.property)
  | inr a =>
    change (f.symm a).val ∈ s ↔ a.val ∉ s
    exact iff_of_true (f.symm a).property a.property

def lift (w : Perm α) : Perm (α × Bool) := Equiv.prodCongr w (Equiv.refl Bool)

def toggle (s : Finset α) : Perm (α × Bool) :=
  let f : α × Bool → α × Bool := fun x => (x.1, if x.1 ∈ s then !x.2 else x.2)
  have hinv : Function.Involutive f := by
    rintro ⟨x,i⟩
    by_cases e : x ∈ s <;> simp [e, f]
  ⟨f, f, hinv, hinv⟩

def comm (w U : Perm (α × Bool)) := U * w * U⁻¹ * w⁻¹

omit [Fintype α] in
private theorem endpoints (w : Perm α) (s : Finset α) (hs : Disjoint s (s.image w)) :
    comm (lift w) (toggle s) = toggle (s ∪ s.image w) := by
  ext ⟨x,b⟩ : 1
  have back : x ∈ s.image w ↔ w⁻¹ x ∈ s := by
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      simpa using ha
    · exact fun e => mem_image.mpr ⟨_,e,Perm.apply_inv_self w x⟩
  simp only [comm, Perm.mul_apply]
  change (w (w⁻¹ x), if w (w⁻¹ x) ∈ s then !(if w⁻¹ x ∈ s then !b else b)
      else (if w⁻¹ x ∈ s then !b else b)) =
      (x, if x ∈ s ∪ s.image w then !b else b)
  simp only [Perm.apply_inv_self, mem_union, back]
  by_cases h : x ∈ s
  · have h' : w⁻¹ x ∉ s := fun e => disjoint_left.mp hs h (back.mpr e)
    simp [h,h']
  · simp [h]


/-- A quarter of the points can be fixed. The other three quarters supply
disjoint edges with exactly half of the points as endpoints. -/
theorem half_support (w : Perm α) {m : ℕ} (size : Fintype.card α = 4 * m)
    (h : 3 * m ≤ (univ.filter fun x => w x ≠ x).card) :
    ∃ U B : Perm (α × Bool),
      comm (lift w) U * B * comm (lift w) U * B⁻¹ = toggle univ := by
  obtain ⟨s,hs,hd⟩ := disjoint_steps w m h
  let t := s ∪ s.image w
  have ht : 2 * t.card = Fintype.card α := by
    rw [show t = s ∪ s.image w from rfl, card_union_of_disjoint hd,
        card_image_of_injective s w.injective, hs, size]
    omega
  obtain ⟨b,hb⟩ := exchange t ht
  refine ⟨toggle s, lift b, ?_⟩
  rw [endpoints w s hd]
  apply mul_right_cancel (b := lift b)
  rw [mul_assoc, inv_mul_cancel, mul_one]
  ext ⟨x,u⟩ : 1
  change (b x, if b x ∈ t then !(if x ∈ t then !u else u)
       else (if x ∈ t then !u else u)) =
       (b x, if b x ∈ (univ : Finset α) then !u else u)
  by_cases e : x ∈ t <;> simp [hb,e]

/-- The four-copy construction for a permutation with at most a quarter fixed. -/
theorem four_copies (w : Perm α)
    (few : 4 * (univ.filter fun x => w x = x).card ≤ Fintype.card α) :
    let W := Equiv.prodCongr (Equiv.refl (Fin 4)) w
    ∃ U B : Perm ((Fin 4 × α) × Bool),
      comm (lift W) U * B * comm (lift W) U * B⁻¹ = toggle univ := by
  let W := Equiv.prodCongr (Equiv.refl (Fin 4)) w
  apply half_support W (m := Fintype.card α) (by simp)
  have hset : (univ.filter fun x => W x ≠ x) =
      (univ : Finset (Fin 4)) ×ˢ (univ.filter fun x => w x = x)ᶜ := by
    ext ⟨i,x⟩
    simp [W]
  rw [hset, card_product, card_univ, Fintype.card_fin, card_compl]
  omega

end Movement
