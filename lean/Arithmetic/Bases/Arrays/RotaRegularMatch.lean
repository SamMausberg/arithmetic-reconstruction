import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Perfect matchings in a finite regular bipartite multigraph
Edges have distinct names. A subgraph is represented by a set of names.
-/
noncomputable section
namespace Rota.Regular
open Set Classical
variable {E A B : Type*} [Finite E] [Finite A] [Finite B]

def part (S : Set E) (l : E → A) (a : A) := {e | e ∈ S ∧ l e = a}

omit [Finite E] [Finite A] in
lemma mem_part {S : Set E} {l : E → A} {a : A} {e : E} :
    e ∈ part S l a ↔ e ∈ S ∧ l e = a := Iff.rfl

omit [Finite A] in
lemma count_on (S : Set E) (l : E → A) (I : Finset A) :
    {e | e ∈ S ∧ l e ∈ I}.ncard = ∑ i ∈ I, (part S l i).ncard := by
  letI := Fintype.ofFinite E
  let p := fun i => (part S l i).toFinset
  have h : (↑I : Set A).PairwiseDisjoint p := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    rintro e he hf
    exact hne ((show l e = i from (Set.mem_toFinset.mp he).2).symm.trans
      (show l e = j from (Set.mem_toFinset.mp hf).2))
  have ht : {e | e ∈ S ∧ l e ∈ I}.toFinset = I.biUnion p := by
    ext e
    simp [p,part,and_comm]
  rw [ncard_eq_toFinset_card',ht, Finset.card_biUnion h]
  exact Finset.sum_congr rfl (fun i _ => (ncard_eq_toFinset_card' _).symm)

omit [Finite A] in
lemma count_all (S : Set E) (l : E → A) [Fintype A] :
    S.ncard = ∑ i, (part S l i).ncard := by
  simpa using count_on S l Finset.univ

omit [Finite A] in
lemma regular_count {S : Set E} {l : E → A} {t : ℕ}
    (hl : ∀ a, (part S l a).ncard = t) (I : Finset A) :
    {e | e ∈ S ∧ l e ∈ I}.ncard = I.card * t := by
  rw [count_on]
  simp [hl]

omit [Finite A] in
lemma total {S : Set E} {l : E → A} {t : ℕ} [Fintype A]
    (hl : ∀ a, (part S l a).ncard = t) : S.ncard = Fintype.card A * t := by
  simpa using regular_count hl Finset.univ

lemma perfect {S : Set E} {l : E → A} {r : E → B} {t : ℕ}
    (ht : 0 < t) (hl : ∀ a, (part S l a).ncard = t)
    (hr : ∀ b, (part S r b).ncard = t) :
    ∃ T : Set E, T ⊆ S ∧ (∀ a, (part T l a).ncard = 1) ∧
      (∀ b, (part T r b).ncard = 1) := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  let V (i : A) := (r '' part S l i).toFinset
  have hv (I : Finset A) : I.card ≤ (I.biUnion V).card := by
    apply Nat.le_of_mul_le_mul_right _ ht
    rw [← regular_count hl I, ← regular_count hr (I.biUnion V)]
    refine ncard_le_ncard ?_
    rintro e ⟨he,hi⟩
    exact ⟨he,Finset.mem_biUnion.mpr ⟨_,hi,Set.mem_toFinset.mpr ⟨e,⟨he,rfl⟩,rfl⟩⟩⟩
  obtain ⟨f,hf,hf'⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' V).mp hv
  have he : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf,Nat.eq_of_mul_eq_mul_right ht ((total hl).symm.trans (total hr))⟩
  have hg (i : A) : ∃ e, e ∈ S ∧ l e = i ∧ r e = f i := by
    obtain ⟨e,⟨h,hl'⟩,hr'⟩ := Set.mem_toFinset.mp (hf' i)
    exact ⟨e,h,hl',hr'⟩
  choose g hgS hgl hgr using hg
  refine ⟨range g,range_subset_iff.mpr hgS,?_,?_⟩
  · intro a
    apply ncard_eq_one.mpr
    refine ⟨g a,?_⟩
    ext e
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact congrArg g ((hgl i).symm.trans hi)
    · rintro rfl
      exact ⟨mem_range_self _,hgl a⟩
  · intro b
    obtain ⟨a,rfl⟩ := he.surjective b
    apply ncard_eq_one.mpr
    refine ⟨g a,?_⟩
    ext e
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact congrArg g (hf ((hgr i).symm.trans hi))
    · rintro rfl
      exact ⟨mem_range_self _,hgr a⟩

end Rota.Regular
