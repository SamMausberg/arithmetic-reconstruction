import Arithmetic.Bases.Exchanges.RotaRouteTriangle

/-!
# Finding two compatible donors by averaging over rows

A label in one helper may already occur in the other. For each row count
all ordered pairs of usable helpers, then remove the pairs in conflict in
either direction. A sum of squares bound keeps many compatible pairs.
-/

noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H : Set α} {x y z : α}

variable [Fintype ι]
namespace Pairs

def free (A : Set ι) (F : ι → Set ι) : Set (ι × ι) :=
  {b | b.1 ∈ A ∧ b.2 ∈ A ∧ b.2 ∉ F b.1 ∧ b.1 ∉ F b.2}

lemma square_bound (A : Set ι) (F : ι → Set ι) (hf : ∀ i, (F i).ncard ≤ μ) :
    A.ncard^2 ≤ (free A F).ncard + 2*μ*A.ncard := by
  let E := {b : ι × ι | b.1 ∈ A ∧ b.2 ∈ F b.1}
  have he : E.ncard ≤ A.ncard*μ := by
    rw [show E.ncard = ∑ i, {l | i ∈ A ∧ l ∈ F i}.ncard from
      count_prod (fun i l ↦ i ∈ A ∧ l ∈ F i),← sum_if_mem]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ A
    · simpa [hi] using hf i
    · simp [hi]
  have hs : A ×ˢ A ⊆ free A F ∪ E ∪ Prod.swap '' E := by
    intro b hb
    by_cases h₁ : b.2 ∈ F b.1
    · exact Or.inl (Or.inr ⟨hb.1,h₁⟩)
    by_cases h₂ : b.1 ∈ F b.2
    · exact Or.inr ⟨b.swap,⟨hb.2,h₂⟩,Prod.swap_swap _⟩
    exact Or.inl (Or.inl ⟨hb.1,hb.2,h₁,h₂⟩)
  have hu := (Set.ncard_le_ncard hs).trans (union_bound
    (union_bound (le_refl (free A F).ncard) he)
    (le_trans (Set.ncard_image_le (f := Prod.swap) (s := E)) he))
  rw [Set.ncard_prod] at hu
  nlinarith only [hu]

lemma average (hι : Fintype.card ι = n) (hμ : 5*μ ≤ n)
    (A : ι → Set ι) (F : ι → ι → Set ι) (hf : ∀ i k, (F i k).ncard ≤ μ)
    (ha : n^2 ≤ 2 * ∑ i, (A i).ncard) :
    n^3 ≤ 20 * ∑ i, (free (A i) (F i)).ncard := by
  have hpt (i : ι) : 4*n*(A i).ncard ≤
      4*(free (A i) (F i)).ncard + 8*μ*(A i).ncard + n^2 := by
    have hsq := square_bound (A i) (F i) (hf i)
    have hbal : 4*n*(A i).ncard ≤ 4*(A i).ncard^2+n^2 := by
      have he : 4*(n : ℤ)*((A i).ncard:ℤ) ≤
          4*((A i).ncard:ℤ)^2+(n:ℤ)^2 := by
        nlinarith only [sq_nonneg ((n:ℤ)-2*((A i).ncard:ℤ))]
      exact_mod_cast he
    nlinarith only [hsq,hbal]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hpt i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,Finset.sum_const,smul_eq_mul,Finset.card_univ,hι] at hs
  nlinarith only [hs,Nat.mul_le_mul_left n ha,
    Nat.mul_le_mul_right (∑ i, (A i).ncard) hμ]

lemma choose (hι : Fintype.card ι = n) (hn : 0 < n) (A : ι → Set (ι × ι))
    (B : ι → ι → Set ι) (hsub : ∀ i k m, (k,m) ∈ A i → i ∈ B k m)
    (ha : n^3 ≤ 20 * ∑ i, (A i).ncard) :
    ∃ k m, n ≤ 20*(B k m).ncard := by
  have hsum : ∑ i, (A i).ncard ≤ ∑ b : ι × ι, (B b.1 b.2).ncard := by
    simp_rw [count_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    split
    · simp [hsub i b.1 b.2 ‹_›]
    · exact Nat.zero_le _
  by_contra! hbad
  have hn' : 0 < Fintype.card ι := hι.symm ▸ hn
  letI : Nonempty ι := Fintype.card_pos_iff.mp hn'
  have he : (20 * ∑ b : ι × ι, (B b.1 b.2).ncard) < n^3 := by
    rw [Finset.mul_sum]
    have ht := Finset.sum_lt_sum_of_nonempty
      (s := (Finset.univ : Finset (ι × ι))) Finset.univ_nonempty
      (fun b _ ↦ hbad b.1 b.2)
    rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_prod,hι] at ht
    exact ht.trans_eq (by ring)
  exact he.not_ge (ha.trans (Nat.mul_le_mul_left 20 hsum))

end Pairs

end Rota.Girth.Route
