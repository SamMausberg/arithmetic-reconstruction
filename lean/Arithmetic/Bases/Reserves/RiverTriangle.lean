import Arithmetic.Bases.Reserves.RiverLocal

/-!
# Two stages of the triangle estimate

First bound the positions which can both be exchanged with two distinct
columns. Then average from two untouched columns down to one. The
statements specialize RotaGirthLocalTriangle and RotaGirthLocalAverage.
-/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Pivot
open scoped Classical
variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {A X : ι → ι → α} {P : ι → ι → Prop} {n d f : ℕ} {i j k l m r : ι}

lemma Space.triangle (h : Space M P n d f) {Q : ι → ι → Prop} (hX : Best M c A Q X) (hkm : k ≠ m)
    (hk : i ∈ outside M Q X j k) (hm : i ∈ outside M Q X j m)
    (hli : l ≠ i) (hfk : ¬ Q l k) (hfm : ¬ Q l m)
    (ha : active M (turn X i j k) k l)
    (h₁ : X l m ∉ face M X k i) (h₂ : X i k ∉ face M X m l)
    (h₃ : X l k ∉ face M X m i) : False := by
  have hjk := h.outside_ne hk
  have hjm := h.outside_ne hm
  have ht := h.transfer hX hk
  have hl : l ∈ outside M Q (turn X i j k) k m := by
    refine ⟨ha, ?_, hfk, hfm⟩
    rw [ht.span, turn_row hli]
    exact h₁
  have hu := h.transfer ht.after hl
  have hi : i ∈ outside M Q (turn (turn X i j k) l k m) m j := by
    refine ⟨hu.cross hli.symm ?_, ?_, hm.2.2.2, hk.2.2.1⟩
    · unfold face
      rw [turn_row hli, turn_rest hX.layout]
      exact h₃
    · rw [hu.span, turn_row hli.symm, turn_left, face,
        turn_rest_other hjm.symm hkm.symm]
      exact h₂
  have hc := (h.transfer hu.after hi).blocked
  unfold face at hc
  rw [turn_row hli.symm, turn_other hjm.symm hkm.symm, turn_rest_other hjk hjm,
    turn_rest hX.layout] at hc
  exact hm.2.1 (M.closure_mono (rest_sub _ _ _) hc)

lemma Space.triangle_row (h : Space M P n d f) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (hkm : k ≠ m)
    (hQk : {r | Q r k}.ncard ≤ f) (hQm : {r | Q r m}.ncard ≤ f) (hb : M.IsBase (col X m))
    (hk : i ∈ outside M Q X j k) (hm : i ∈ outside M Q X j m) :
    Fintype.card ι ≤ 5 * d + 3 * f +
      ({l | X l m ∈ face M X k i} ∪ {l | X l k ∈ face M X m i}).ncard := by
  let U := {i} ∪ {l | Q l k} ∪ {l | Q l m} ∪
    {l | ¬ active M (turn X i j k) k l} ∪ {l | X i k ∈ face M X m l}
  have hU : U.ncard ≤ 5 * d + 3 * f := by
    have ht := h.transfer hX hk
    have he : U.ncard ≤ 1 + f + f + d + d :=
      union_bound (union_bound (union_bound (union_bound
        (Set.ncard_singleton i).le hQk) hQm)
          (h.inactive ht.after.layout ht.defect).le)
            (h.omissions hb (layout_notMem hX.layout hkm i))
    have := h.size.dpos
    omega
  refine (cover U _ ?_).trans (Nat.add_le_add_right hU _)
  intro l
  by_contra hn
  have h₀ : l ≠ i := fun he ↦ hn (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl he)))))
  have h₁ : ¬ Q l k := fun he ↦ hn (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr he)))))
  have h₂ : ¬ Q l m := fun he ↦ hn (Or.inl (Or.inl (Or.inl (Or.inr he))))
  have h₃ : active M (turn X i j k) k l := by
    by_contra he
    exact hn (Or.inl (Or.inl (Or.inr he)))
  exact h.triangle hX hkm hk hm h₀ h₁ h₂ h₃
    (fun he ↦ hn (Or.inr (Or.inl he))) (fun he ↦ hn (Or.inl (Or.inr he)))
    (fun he ↦ hn (Or.inr (Or.inr he)))

lemma Space.common_on (h : Space M P n d f) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (j : ι) (hkm : k ≠ m)
    (hQk : {r | Q r k}.ncard ≤ f) (hQm : {r | Q r m}.ncard ≤ f) :
    (outside M Q X j k ∩ outside M Q X j m).ncard ≤ 4 * d := by
  let S := outside M Q X j k ∩ outside M Q X j m
  by_cases hS : S.ncard < d
  · change S.ncard ≤ 4 * d
    omega
  have hk := h.base_of_many hX ((le_of_not_gt hS).trans
    (Set.ncard_le_ncard (show S ⊆ outside M Q X j k from Set.inter_subset_left)))
  have hm := h.base_of_many hX ((le_of_not_gt hS).trans
    (Set.ncard_le_ncard (show S ⊆ outside M Q X j m from Set.inter_subset_right)))
  let R := fun i ↦ {l | X l m ∈ face M X k i} ∪ {l | X l k ∈ face M X m i}
  have hcol : ∀ l, {i | l ∈ R i}.ncard ≤ 2 * d := by
    intro l
    rw [two_mul]
    exact union_bound (h.omissions hk (layout_notMem hX.layout hkm.symm l))
      (h.omissions hm (layout_notMem hX.layout hkm l))
  have hg := grid S R (fun _ hi ↦ h.triangle_row hX hkm hQk hQm hm hi.1 hi.2) hcol
  rw [h.rows] at hg
  exact h.size.coarse hg

lemma Space.common (h : Space M P n d f) (hX : Best M c A P X)
    (j : ι) (hkm : k ≠ m) :
    (outside M P X j k ∩ outside M P X j m).ncard ≤ 4 * d :=
  h.common_on hX j hkm (h.freeze k) (h.freeze m)

omit [Fintype α] in
lemma Space.fresh (h : Space M P n d f) (j k m : ι) :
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
  have := h.size.big
  omega

lemma Space.two_untouched (h : Space M P n d f) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (hQk : {r | Q r k}.ncard ≤ f) (hQl : {r | Q r l}.ncard ≤ f) (hQm : {r | Q r m}.ncard ≤ f)
    (hmj : m ≠ j) (hmk : m ≠ k) (hlj : l ≠ j) (hlk : l ≠ k) (hlm : l ≠ m)
    (hi : i ∈ outside M Q X j k) :
    Fintype.card ι ≤ 5 * d + 3 * f +
      ({r | X r l ∈ face M X k i} ∪ {r | X r m ∈ face M X k i}).ncard := by
  have ht := h.transfer hX hi
  let Y := turn X i j k
  let U := {r | ¬ active M Y k r} ∪ {r | Q r k} ∪ {r | Q r l} ∪ {r | Q r m} ∪
    (outside M Q Y k l ∩ outside M Q Y k m)
  have hU : U.ncard ≤ 5 * d + 3 * f := by
    have he : U.ncard ≤ d + f + f + f + 4 * d :=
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

lemma Space.first_on (h : Space M P n d f) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (hQk : {r | Q r k}.ncard ≤ f) (hQl : {r | Q r l}.ncard ≤ f) (hQm : {r | Q r m}.ncard ≤ f)
    (hmj : m ≠ j) (hmk : m ≠ k) (hlj : l ≠ j) (hlk : l ≠ k) (hlm : l ≠ m) :
    (outside M Q X j k).ncard ≤ 4 * d := by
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

lemma Space.first (h : Space M P n d f) (hX : Best M c A P X) (j k : ι) :
    (outside M P X j k).ncard ≤ 4 * d := by
  obtain ⟨m, hmj, hmk, _⟩ := h.fresh j k k
  obtain ⟨l, hlj, hlk, hlm⟩ := h.fresh j k m
  exact h.first_on hX (h.freeze k) (h.freeze l) (h.freeze m) hmj hmk hlj hlk hlm

lemma Space.one_untouched (h : Space M P n d f) (hX : Best M c A P X)
    (hmj : m ≠ j) (hmk : m ≠ k) (hi : i ∈ outside M P X j k) :
    Fintype.card ι ≤ 5 * d + 2 * f + {r | X r m ∈ face M X k i}.ncard := by
  have ht := h.transfer hX hi
  let Y := turn X i j k
  let U := {r | ¬ active M Y k r} ∪ {r | P r k} ∪ {r | P r m} ∪ outside M P Y k m
  have hU : U.ncard ≤ 5 * d + 2 * f := by
    have he : U.ncard ≤ d + f + f + 4 * d :=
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


end Rota.Girth.River
