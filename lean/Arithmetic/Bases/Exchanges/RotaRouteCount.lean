import Arithmetic.Bases.Exchanges.RotaRouteData

/-! # Multiplicity estimates on rows and columns -/

noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H W : Set α} {x y z : α}

variable [Fintype α] [Fintype ι]

omit [Fintype α] in
lemma sum_rows (hX : Layout c X) (H : Set α) :
    (∑ i, {l | X i l ∈ H}.ncard) = H.ncard := by
  let S : Set (ι × ι) := {u | Function.uncurry X u ∈ H}
  have hs : Function.uncurry X '' S = H := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    intro hx
    obtain ⟨u,rfl⟩ := hX.1.2 x
    exact ⟨u,hx,rfl⟩
  have hcard : S.ncard = H.ncard := by rw [← Set.ncard_image_of_injective S hX.1.1,hs]
  exact (count_prod (fun i l ↦ X i l ∈ H)).symm.trans hcard

omit [Fintype α] in
lemma high_count {q : ℕ} (hn : 0 < n) (f : ι → ℕ)
    (hf : ∑ i, f i ≤ μ*n) (hs : ∀ i ∈ S, n ≤ q*f i) : S.ncard ≤ q*μ := by
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [← sum_if_mem S, Nat.mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left q hf)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    split
    · exact hs i ‹_›
    · exact Nat.zero_le _

def hits (p : α → β) (X : ι → ι → α) (j l : ι) : Set ι :=
  {i | p (X i l) ∈ seen p X j}

def emptySlots (p : α → β) (X : ι → ι → α) (i l : ι) : Set ι :=
  {m | p (X i m) ∉ seen p X l}

omit [Fintype α] [Fintype ι] in
lemma hits_card (hc : Clean p X) (j l : ι) :
    (hits p X j l).ncard = (seen p X j ∩ seen p X l).ncard := by
  rw [← Set.ncard_image_of_injective (hits p X j l) (hc l)]
  congr 1
  ext b
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi,in_seen _ _ _ _⟩
  · rintro ⟨h,⟨i,rfl⟩⟩
    exact ⟨i,h,rfl⟩

omit [Fintype α] [Fintype ι] in
lemma hits_symm (hc : Clean p X) (j l : ι) :
    (hits p X j l).ncard = (hits p X l j).ncard := by
  rw [hits_card hc,hits_card hc,Set.inter_comm]

namespace Data

variable (h : Data M c p P n d μ W)
include h

lemma preimage {W : Set β} (hw : W.Finite) : (p ⁻¹' W).ncard ≤ μ*W.ncard := by
  induction W,hw using Set.Finite.induction_on with
  | empty => simp
  | @insert b W hb hw ih =>
    rw [Set.ncard_insert_of_notMem hb hw,Nat.mul_succ]
    refine (Set.ncard_le_ncard ?_).trans (union_bound ih (h.mult b))
    intro x hx
    exact Or.symm hx

lemma high_rank {Z : Set α} (hz : W ⊆ Z) (hw : n^2 ≤ 5*(H \ Z).ncard) :
    n-d ≤ rk M H := by
  have hpre := h.preimage ((Set.toFinite (H \ Z)).image p)
  have hu := (Set.ncard_le_ncard (Set.subset_preimage_image p (H \ Z))).trans hpre
  have hcard : n ≤ (p '' (H \ Z)).ncard := by
    by_contra! hn
    have hbound := Nat.mul_le_mul_right (p '' (H \ Z)).ncard h.low
    nlinarith only [hw,hu,hbound,Nat.mul_lt_mul_of_pos_left hn h.size.npos]
  obtain ⟨U,hU,he⟩ := (Set.surjOn_image p (H \ Z)).exists_bijOn_subset
  rw [← he.image_eq,Set.ncard_image_of_injOn he.injOn] at hcard
  obtain ⟨T,ht,htc⟩ := Set.exists_subset_card_eq ((Nat.sub_le n d).trans hcard)
  have hi : M.Indep (T ∩ W) := by
    have hnone : T ∩ W = ∅ := Set.eq_empty_of_forall_notMem
      (fun _ hx ↦ (hU (ht hx.1)).2 (hz hx.2))
    rw [hnone]; exact M.empty_indep
  rw [← htc,← rk_of_indep (h.high T (he.injOn.mono ht) hi htc.le)]
  exact rk_mono M (ht.trans (hU.trans Set.diff_subset))

lemma seen_mass (X : ι → ι → α) (j : ι) : (p ⁻¹' seen p X j).ncard ≤ μ*n := by
  apply le_trans (h.preimage (Set.finite_range _))
  apply Nat.mul_le_mul_left
  rw [← Set.image_univ]
  exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ,Nat.card_eq_fintype_card,h.rows])

lemma clash (hX : Layout c X) (b : β) : {l | b ∈ seen p X l}.ncard ≤ μ := by
  let H := {x | p x = b}
  have he : ∀ l, (if b ∈ seen p X l then 1 else 0) ≤ {i | X i l ∈ H}.ncard := by
    intro l
    split
    · obtain ⟨i,hi⟩ := ‹b ∈ seen p X l›
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨i,hi⟩
    · exact Nat.zero_le _
  rw [count_sum]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ he i)).trans
    ((sum_positions hX H).le.trans (h.mult _))

lemma overlaps (hX : Layout c X) (j : ι) (q : ℕ) :
    {l | n < q*(hits p X j l).ncard}.ncard ≤ q*μ := by
  refine high_count h.size.npos (fun l ↦ (hits p X j l).ncard) ?_ (fun _ h ↦ le_of_lt h)
  exact (sum_positions hX (p ⁻¹' seen p X j)).le.trans (h.seen_mass X j)

lemma full_rows (hX : Layout c X) (l : ι) :
    {i | 2*(emptySlots p X i l).ncard < n}.ncard ≤ 2*μ := by
  let f (i : ι) := {m | p (X i m) ∈ seen p X l}.ncard
  refine high_count h.size.npos f ?_ ?_
  · exact (sum_rows hX (p ⁻¹' seen p X l)).le.trans (h.seen_mass X l)
  intro i hi
  have hc : f i + (emptySlots p X i l).ncard = n := by
    have he := Set.ncard_add_ncard_compl {m | p (X i m) ∈ seen p X l}
    rw [Nat.card_eq_fintype_card,h.rows] at he
    exact he
  change 2*(emptySlots p X i l).ncard < n at hi
  omega

end Data

end Rota.Girth.Route
