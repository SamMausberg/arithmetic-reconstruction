import Arithmetic.Bases.LabelledGirth.RotaGirthLocalSwap

/-!
# The local obstruction: three swaps

Start with an active row admitting two exchanges out of one deficient
column. After exchanging with the first alternative, try a second row
to move the defect into the other alternative. The original row then
closes a triangle of swaps and would improve the score. Counting the
exceptions bounds the common eligible rows.
-/

noncomputable section
namespace Rota.Girth.Pivot

open Set Matroid

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {A X : ι → ι → α} {P : ι → ι → Prop} {n d a f : ℕ} {i j k l m : ι}

lemma Setup.triangle (h : Setup M P n d a f) {Q : ι → ι → Prop} (hX : Best M c A Q X) (hkm : k ≠ m)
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

omit [Fintype α] [Fintype ι] in
lemma union_bound {U V : Set ι} {u v : ℕ} (hu : U.ncard ≤ u) (hv : V.ncard ≤ v) :
    (U ∪ V).ncard ≤ u + v :=
  (Set.ncard_union_le _ _).trans (Nat.add_le_add hu hv)

lemma Setup.triangle_row (h : Setup M P n d a f) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (hkm : k ≠ m)
    (hQk : {r | Q r k}.ncard ≤ f) (hQm : {r | Q r m}.ncard ≤ f) (hb : M.IsBase (col X m))
    (hk : i ∈ outside M Q X j k) (hm : i ∈ outside M Q X j m) :
    Fintype.card ι ≤ 4 * d + 3 * f +
      ({l | X l m ∈ face M X k i} ∪ {l | X l k ∈ face M X m i}).ncard := by
  let U := {i} ∪ {l | Q l k} ∪ {l | Q l m} ∪
    {l | ¬ active M (turn X i j k) k l} ∪ {l | X i k ∈ face M X m l}
  have hU : U.ncard ≤ 4 * d + 3 * f := by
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

lemma Setup.common_on (h : Setup M P n d a f) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (j : ι) (hkm : k ≠ m)
    (hQk : {r | Q r k}.ncard ≤ f) (hQm : {r | Q r m}.ncard ≤ f) :
    (outside M Q X j k ∩ outside M Q X j m).ncard ≤ 3 * d := by
  let S := outside M Q X j k ∩ outside M Q X j m
  by_cases hS : S.ncard < d
  · change S.ncard ≤ 3 * d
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

lemma Setup.common (h : Setup M P n d a f) (hX : Best M c A P X)
    (j : ι) (hkm : k ≠ m) :
    (outside M P X j k ∩ outside M P X j m).ncard ≤ 3 * d :=
  h.common_on hX j hkm (h.freeze k) (h.freeze m)

end Rota.Girth.Pivot
