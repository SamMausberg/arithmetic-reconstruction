import Arithmetic.Bases.RepeatedPoints.RotaFullRectCount

/-! Column choices satisfying two simultaneous absence conditions. -/
noncomputable section
namespace Rota.Girth.Rect
open Set Matroid Pivot Route
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V B : ι → ι → α} {P Q : ι → ι → Prop} {n d b : ℕ}
    {i j k l m a r s t : ι} {S T E A C : Set ι} {H Δ : Set α} {x y z : α}
    {o : Option ι}

variable [Fintype α] [Fintype ι]

def donor (p : α → β) (X : ι → ι → α) (S : Set ι) (H : Set α) (j i k : ι) : Prop :=
  k ∉ S ∧ X i k ∉ H ∧ p (X i j) ∉ seen p X k ∧ p (X i k) ∉ seen p X j

def ready (M : Matroid α) (X : ι → ι → α) (A C : Set ι) (H : Set α) (j : ι) : Set ι :=
  {i ∈ A | active M X j i ∧ 2*{l ∈ C | X i l ∈ H}.ncard ≤ C.ncard}

omit [Fintype ι] [Fintype α] in
lemma donor.distinct (h : donor p X S H j i k) : k ≠ j :=
  by rintro rfl; exact h.2.2.1 (in_seen _ _ _ _)

namespace Room

variable (h : Room M c p P B Δ A C n d b)
include h

omit [Fintype α] in
lemma donors (hX : Layout c X) (hf : fixes B P X)
    (hi : i ∈ A) (hj : j ∈ C) (hl : l ∈ C)
    (hs : S.ncard ≤ b/100) (hh : 2*{k ∈ C | X i k ∈ H}.ncard ≤ b) :
    b ≤ 3*{k ∈ C | donor p X S H j i k ∧ donor p X S H l i k}.ncard := by
  let bad (r : ι) := {k ∈ C | p (X i r) ∈ seen p X k} ∪ {k ∈ C | p (X i k) ∈ seen p X r}
  have hu (r : ι) (hr : r ∈ C) : (bad r).ncard ≤ b/100 + b/100 :=
    union_bound (h.clash hX hf i hi r hr) (h.hit hX hf i hi r hr)
  let W := S ∪ {k ∈ C | X i k ∈ H} ∪ bad j ∪ bad l
  have hw : W.ncard ≤ b/100 + {k ∈ C | X i k ∈ H}.ncard +
      (b/100+b/100) + (b/100+b/100) :=
    union_bound (union_bound (union_bound hs (le_refl _)) (hu j hj)) (hu l hl)
  have sub : C \ W ⊆ {k ∈ C | donor p X S H j i k ∧ donor p X S H l i k} := by
    intro k hk
    have hn := hk.2
    simp only [W,bad,Set.mem_union,Set.mem_setOf_eq,hk.1,true_and,not_or] at hn
    exact ⟨hk.1,⟨hn.1.1.1,hn.1.1.2,hn.1.2⟩,hn.1.1.1,hn.1.1.2,hn.2⟩
  have := Set.ncard_le_ncard_diff_add_ncard C W
  have := Set.ncard_le_ncard sub
  have := h.cols
  omega

omit [Fintype α] in
lemma donors_empty (hX : Layout c X) (hf : fixes B P X)
    (hi : i ∈ A) (hj : j ∈ C) (hl : l ∈ C) :
    b ≤ 3*{k ∈ C | donor p X ∅ ∅ j i k ∧ donor p X ∅ ∅ l i k}.ncard :=
  h.donors hX hf hi hj hl (by simp) (by simp)

lemma ready_many (hX : Layout c X) (hf : fixes B P X) (hc : Clean p X)
    (hd : ¬ M.IsBase (col X j)) (hl : thin Δ H) :
    A.ncard ≤ 3*(ready M X A C H j).ncard := by
  let D := {i ∈ A | C.ncard < 2*{l ∈ C | X i l ∈ H}.ncard}
  have hs : D.ncard*b ≤ 2*(Δ ∩ H).ncard := by
    rw [← h.rows_sum hX hf,Finset.mul_sum]
    have he : D.ncard*b = ∑ _i ∈ D.toFinset, b := by
      rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card']
    rw [he]
    refine le_trans (Finset.sum_le_sum (s := D.toFinset)
      (g := fun i ↦ 2*{l ∈ C | X i l ∈ H}.ncard) ?_) ?_
    · exact fun i hi ↦ h.cols.symm.le.trans (Set.mem_toFinset.mp hi).2.le
    exact Finset.sum_le_sum_of_subset (fun i hi ↦
      Set.mem_toFinset.mpr (Set.mem_toFinset.mp hi).1)
  have he : 2*D.ncard < A.ncard := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    rw [Nat.mul_assoc,← h.mass]
    exact (Nat.mul_le_mul_left 2 hs).trans_lt (by
      rw [← Nat.mul_assoc]
      exact hl)
  have sub : A ⊆ ready M X A C H j ∪ D ∪ {i | ¬ active M X j i} := by
    intro i hi
    by_cases ha : active M X j i
    · rcases le_or_gt (2*{l ∈ C | X i l ∈ H}.ncard) C.ncard with hle|hlt
      · exact Or.inl (Or.inl ⟨hi,ha,hle⟩)
      exact Or.inl (Or.inr ⟨hi,hlt⟩)
    exact Or.inr ha
  have := (Set.ncard_le_ncard sub).trans (union_bound
    (Set.ncard_union_le _ _) (h.inactive hX hc hd).le)
  have := h.many
  omega

omit [Fintype α] in
lemma choose_column (hX : Layout c X) (hf : fixes B P X)
    (hs : S.ncard ≤ b/100) (hj : j ∈ C) (hl : l ∈ C)
    {D : Set ι} (hD : D ⊆ ready M X A C H j) :
    ∃ k ∈ C, D.ncard ≤ 3*{i ∈ D | donor p X S H j i k ∧ donor p X S H l i k}.ncard := by
  refine average D C _ (by rw [h.cols]; have := h.large; omega) ?_
  intro i hi
  rw [h.cols]
  exact h.donors hX hf (hD hi).1 hj hl hs ((hD hi).2.2.trans_eq h.cols)

lemma ample (hX : Layout c X) (hf : fixes B P X) (hc : Clean p X)
    (hs : S.ncard ≤ b/100) (hd : ¬ M.IsBase (col X j)) (hl : thin Δ H) :
    ∃ k ∈ C, A.ncard ≤ 9*{i ∈ ready M X A C H j | donor p X S H j i k}.ncard := by
  have hj := h.interior hf hd
  obtain ⟨k,hk,he⟩ := h.choose_column hX hf hs hj hj
    (Set.Subset.rfl : ready M X A C H j ⊆ _)
  simp only [and_self] at he
  exact ⟨k,hk,by have := h.ready_many hX hf hc hd hl; omega⟩

lemma flex_helper (hX : Layout c X) (hc : Clean p X) (hf : fixes B P X)
    (hs : S.ncard ≤ b/100) (hd : ¬ M.IsBase (col X j)) (hl : thin Δ H) :
    ∃ i l, l ∉ S ∧ l ≠ j ∧ ¬ P i j ∧ ¬ P i l ∧ active M X j i ∧
      X i l ∉ H ∧ flexible M X Δ l i ∧ Clean p (turn X i j l) := by
  obtain ⟨k,hk,he⟩ := h.ample hX hf hc hs hd hl
  let D := {i ∈ ready M X A C H j | donor p X S H j i k}
  have hex : ∃ i ∈ D, flexible M X Δ k i := by
    by_contra! hn
    have ht := (Set.ncard_le_ncard (show D ⊆ {i | ¬ flexible M X Δ k i}
      from fun i hi ↦ hn i hi)).trans (h.nonflex_count hX hf hc hk)
    change A.ncard ≤ 9*D.ncard at he
    have := h.pos
    have := h.many
    omega
  obtain ⟨i,⟨hr,hdon⟩,hflex⟩ := hex
  exact ⟨i,k,hdon.1,hdon.distinct,(h.free _ _).mpr ⟨hr.1,h.interior hf hd⟩,
    (h.free _ _).mpr ⟨hr.1,hk⟩,hr.2.1,hdon.2.1,hflex,hc.turn_clean hdon.2.2.2 hdon.2.2.1⟩

end Room
end Rota.Girth.Rect
