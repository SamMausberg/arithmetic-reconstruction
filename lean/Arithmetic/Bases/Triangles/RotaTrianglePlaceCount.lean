import Arithmetic.Bases.Triangles.RotaTriangleRef
import Arithmetic.Bases.Arrays.RotaRegularMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds on excluded choices for the greedy assignment. -/
noncomputable section
namespace Rota.Triangle
open Set
open scoped Classical
variable {G α τ : Type*}
namespace Positive.Place

lemma union_bound [Fintype α] [Fintype G] (s : Set α) (T : α → Set G) (b : ℕ)
    (h : ∀ a ∈ s, (T a).ncard ≤ b) :
    (⋃ a ∈ s, T a).ncard ≤ s.ncard * b := by
  have he : (⋃ a ∈ s, T a).toFinset = s.toFinset.biUnion (fun a => (T a).toFinset) := by
    ext x
    simp
  rw [ncard_eq_toFinset_card',he,ncard_eq_toFinset_card']
  refine Finset.card_biUnion_le.trans ?_
  rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i hi => by
    rw [← ncard_eq_toFinset_card']
    exact h i (mem_toFinset.mp hi)

def Cost (P : G → Prop) (b : ℕ) : Prop := {x | ¬ P x}.ncard ≤ b

variable [Fintype G]

lemma Cost.mono {P Q : G → Prop} {b c : ℕ} (h : Cost P b)
    (hbc : b ≤ c) (hi : ∀ x, P x → Q x) : Cost Q c := by
  apply le_trans _ (le_trans h hbc)
  exact ncard_le_ncard fun x hx hP => hx (hi x hP)

lemma Cost.both {P Q : G → Prop} {b c : ℕ} (h : Cost P b)
    (k : Cost Q c) : Cost (fun x => P x ∧ Q x) (b+c) := by
  apply le_trans _ ((ncard_union_le _ _).trans (Nat.add_le_add h k))
  exact ncard_le_ncard (by simp only [subset_def,mem_setOf,mem_union]; tauto)

lemma Cost.exists_good {P : G → Prop} {b : ℕ} (h : Cost P b)
    (lt : b < Fintype.card G) : ∃ x, P x := by
  have hs : {x | ¬ P x}.ncard < (univ : Set G).ncard := by
    rw [ncard_univ,Nat.card_eq_fintype_card]
    exact lt_of_le_of_lt h lt
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_ncard_lt_ncard hs
  exact ⟨x,by simpa using hx⟩

omit [Fintype G] in
lemma cost_ne (y : G) : Cost (fun x => x ≠ y) 1 := by
  simp [Cost,Set.setOf_eq_eq_singleton]

omit [Fintype G] in
lemma cost_avoid {β : Type*} [Fintype β] {P : Set β} {b : ℕ}
    (f : G → β) (hf : Function.Injective f) (h : P.ncard ≤ b) :
    Cost (fun x => f x ∉ P) b := by
  refine le_trans ?_ h
  apply ncard_le_ncard_of_injOn f _ hf.injOn
  exact fun x hx => by simpa using hx

lemma cost_all [Fintype α] {P : α → G → Prop} {b c : ℕ} {A : Set α}
    (hA : A.ncard ≤ c) (hp : ∀ i ∈ A, Cost (P i) b) :
    Cost (fun x => ∀ i ∈ A, P i x) (c*b) := by
  have h := union_bound A (fun i => {x | ¬ P i x}) b hp
  refine le_trans ?_ (h.trans (Nat.mul_le_mul_right _ hA))
  refine ncard_le_ncard ?_
  intro x hx
  simp only [mem_setOf,not_forall] at hx
  simpa using hx

lemma cost_three {P : Fin 3 → G → Prop} {b : ℕ}
    (hp : ∀ i, Cost (P i) b) : Cost (fun x => ∀ i, P i x) (3*b) := by
  have hA : (univ : Set (Fin 3)).ncard ≤ 3 := by simp
  simpa using (cost_all (P := P) hA (fun i _ => hp i))

omit [Fintype G] in
lemma cost_of_when (P : Prop) (Q : G → Prop) {b : ℕ}
    (h : P → Cost Q b) : Cost (fun x => P → Q x) b := by
  by_cases hp : P
  · simpa [hp] using h hp
  simp [Cost,hp]

end Positive.Place
end Rota.Triangle
