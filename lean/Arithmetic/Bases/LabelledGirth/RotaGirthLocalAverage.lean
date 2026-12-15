import Arithmetic.Bases.LabelledGirth.RotaGirthLocalTriangle

/-!
# The local obstruction: averaging the new spans

A pivot into a fixed donor leaves every other donor untouched. First use
the estimate on pairs of untouched columns to give a coarse bound in all
layouts. Repeating with just one untouched column sharpens the coefficient.
-/

noncomputable section
namespace Rota.Girth.Pivot

open Set Matroid

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {A X : ι → ι → α} {P : ι → ι → Prop} {n d a f : ℕ} {i j k l m r : ι}

omit [Fintype α] in
lemma Setup.fresh (h : Setup M P n d a f) (j k m : ι) :
    ∃ l, l ≠ j ∧ l ≠ k ∧ l ≠ m := by
  by_contra hn
  have hs : (Set.univ : Set ι) ⊆ insert j (insert k {m}) := by
    intro l _
    by_cases hj : l = j
    · exact Or.inl hj
    by_cases hk : l = k
    · exact Or.inr (Or.inl hk)
    exact Or.inr (Or.inr (by_contradiction fun hm ↦ hn ⟨l, hj, hk, hm⟩))
  have hl := (Set.ncard_le_ncard hs).trans (Set.ncard_insert_le _ _)
  have he := Set.ncard_insert_le k {m}
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, h.rows] at hl
  rw [Set.ncard_singleton] at he
  have := h.size.dpos
  have := h.size.nbig
  omega

omit [Fintype α] in
lemma Transfer.new_out (ht : Transfer M c A P X i j k)
    (hmj : m ≠ j) (hmk : m ≠ k)
    (ha : active M (turn X i j k) k r) (hfk : ¬ P r k) (hfm : ¬ P r m)
    (ho : X r m ∉ face M X k i) :
    r ∈ outside M P (turn X i j k) k m := by
  refine ⟨ha, ?_, hfk, hfm⟩
  rw [turn_other hmj hmk, ht.span]
  exact ho

lemma Setup.two_untouched (h : Setup M P n d a f) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (hQk : {r | Q r k}.ncard ≤ f) (hQl : {r | Q r l}.ncard ≤ f) (hQm : {r | Q r m}.ncard ≤ f)
    (hmj : m ≠ j) (hmk : m ≠ k) (hlj : l ≠ j) (hlk : l ≠ k) (hlm : l ≠ m)
    (hi : i ∈ outside M Q X j k) :
    Fintype.card ι ≤ 4 * d + 3 * f +
      ({r | X r l ∈ face M X k i} ∪ {r | X r m ∈ face M X k i}).ncard := by
  have ht := h.transfer hX hi
  let Y := turn X i j k
  let U := {r | ¬ active M Y k r} ∪ {r | Q r k} ∪ {r | Q r l} ∪ {r | Q r m} ∪
    (outside M Q Y k l ∩ outside M Q Y k m)
  have hU : U.ncard ≤ 4 * d + 3 * f := by
    have he : U.ncard ≤ d + f + f + f + 3 * d :=
      union_bound (union_bound (union_bound (union_bound
        (h.inactive ht.after.layout ht.defect).le hQk) hQl)
          hQm) (h.common_on ht.after k hlm hQl hQm)
    omega
  refine (cover U _ ?_).trans (Nat.add_le_add_right hU _)
  intro r
  by_contra hn
  have ha : active M Y k r := by
    by_contra he
    exact hn (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl he)))))
  have hfk : ¬ Q r k := fun he ↦ hn (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr he)))))
  have hfl : ¬ Q r l := fun he ↦ hn (Or.inl (Or.inl (Or.inl (Or.inr he))))
  have hfm : ¬ Q r m := fun he ↦ hn (Or.inl (Or.inl (Or.inr he)))
  exact hn (Or.inl (Or.inr
    ⟨ht.new_out hlj hlk ha hfk hfl (fun he ↦ hn (Or.inr (Or.inl he))),
     ht.new_out hmj hmk ha hfk hfm (fun he ↦ hn (Or.inr (Or.inr he)))⟩))

lemma Setup.first_on (h : Setup M P n d a f) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (hQk : {r | Q r k}.ncard ≤ f) (hQl : {r | Q r l}.ncard ≤ f) (hQm : {r | Q r m}.ncard ≤ f)
    (hmj : m ≠ j) (hmk : m ≠ k) (hlj : l ≠ j) (hlk : l ≠ k) (hlm : l ≠ m) :
    (outside M Q X j k).ncard ≤ 3 * d := by
  by_cases hq : (outside M Q X j k).ncard < d
  · omega
  have hb := h.base_of_many hX (le_of_not_gt hq)
  let R := fun i ↦ {r | X r l ∈ face M X k i} ∪ {r | X r m ∈ face M X k i}
  have hcol : ∀ r, {i | r ∈ R i}.ncard ≤ 2 * d := by
    intro r
    rw [two_mul]
    exact union_bound (h.omissions hb (layout_notMem hX.layout hlk r))
      (h.omissions hb (layout_notMem hX.layout hmk r))
  have hg := grid (outside M Q X j k) R
    (fun _ hi ↦ h.two_untouched hX hQk hQl hQm hmj hmk hlj hlk hlm hi) hcol
  rw [h.rows] at hg
  exact h.size.coarse hg

lemma Setup.first (h : Setup M P n d a f) (hX : Best M c A P X) (j k : ι) :
    (outside M P X j k).ncard ≤ 3 * d := by
  obtain ⟨m, hmj, hmk, _⟩ := h.fresh j k k
  obtain ⟨l, hlj, hlk, hlm⟩ := h.fresh j k m
  exact h.first_on hX (h.freeze k) (h.freeze l) (h.freeze m) hmj hmk hlj hlk hlm

lemma Setup.one_untouched (h : Setup M P n d a f) (hX : Best M c A P X)
    (hmj : m ≠ j) (hmk : m ≠ k) (hi : i ∈ outside M P X j k) :
    Fintype.card ι ≤ 4 * d + 2 * f + {r | X r m ∈ face M X k i}.ncard := by
  have ht := h.transfer hX hi
  let Y := turn X i j k
  let U := {r | ¬ active M Y k r} ∪ {r | P r k} ∪ {r | P r m} ∪ outside M P Y k m
  have hU : U.ncard ≤ 4 * d + 2 * f := by
    have he : U.ncard ≤ d + f + f + 3 * d :=
      union_bound (union_bound (union_bound
        (h.inactive ht.after.layout ht.defect).le (h.freeze k))
          (h.freeze m)) (h.first ht.after k m)
    omega
  refine (cover U _ ?_).trans (Nat.add_le_add_right hU _)
  intro r
  by_contra hn
  have ha : active M Y k r := by
    by_contra he
    exact hn (Or.inl (Or.inl (Or.inl (Or.inl he))))
  have hfk : ¬ P r k := fun he ↦ hn (Or.inl (Or.inl (Or.inl (Or.inr he))))
  have hfm : ¬ P r m := fun he ↦ hn (Or.inl (Or.inl (Or.inr he)))
  exact hn (Or.inl (Or.inr (ht.new_out hmj hmk ha hfk hfm (fun he ↦ hn (Or.inr he)))))

lemma Setup.final_bound (h : Setup M P n d a f) (hX : Best M c A P X) (j k : ι) :
    a * (outside M P X j k).ncard ≤ (a + 20) * d := by
  by_cases hq : (outside M P X j k).ncard < d
  · exact Nat.mul_le_mul (Nat.le_add_right _ _) hq.le
  have hb := h.base_of_many hX (le_of_not_gt hq)
  obtain ⟨m, hmj, hmk, _⟩ := h.fresh j k k
  let R := fun i ↦ {r | X r m ∈ face M X k i}
  have hcol : ∀ r, {i | r ∈ R i}.ncard ≤ d :=
    fun r ↦ h.omissions hb (layout_notMem hX.layout hmk r)
  have hg := grid (outside M P X j k) R (fun _ hi ↦ h.one_untouched hX hmj hmk hi) hcol
  rw [h.rows] at hg
  exact h.size.sharp hg

end Rota.Girth.Pivot
