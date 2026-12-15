import Arithmetic.Bases.Exchanges.RotaTreeSparseSpec

/-!
# Repair and activation away from reserved columns

A sparse deficient column can be improved while avoiding a small
reservation. A sparse coordinate span in a deficient column also
admits a flexible helper outside the reservation.
-/

noncomputable section
namespace Rota.Girth.Pivot

open Set Matroid

variable {α ι : Type*} [Fintype α] [Fintype ι]
  {n d : ℕ} {M : Matroid α} {P : ι → ι → Prop} {c : α → ι}
  {X : ι → ι → α} {j k : ι} {S : Set ι}

private lemma Setup.sparse_contra (h : Large M P n d) {H : Set α}
    (he : Fintype.card α = n ^ 2) (hs : Sparse n H)
    (hb : (Set.univ \ H).ncard ≤ (n / 100 + 1 + 12 * d) * n) : False := by
  have hc := Set.ncard_diff_add_ncard_of_subset (Set.subset_univ H)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, he] at hc
  have hlo : 2 * (n / 100 + 1 + 12 * d) ≤ n := by
    have := h.size.nbig
    have := h.big_n
    omega
  unfold Sparse at hs
  nlinarith only [hs, hc, hb, Nat.mul_le_mul_right n hlo]

lemma Setup.repair_many (h : Large M P n d) (hX : Layout c X) (hs : S.ncard ≤ n / 100)
    (hj : ¬ M.IsBase (col X j)) (hl : Sparse n (M.closure (col X j))) :
    ∃ Y, Layout c Y ∧ fixes X P Y ∧ score M X < score M Y ∧
      ∀ k ∈ S, k ≠ j → ∀ i, Y i k = X i k := by
  by_contra hn
  have hblocked : Blocked M c P X (S \ {j}) 4 := by
    intro Y U hy _
    by_contra! hinc
    exact hn ⟨Y,hy.layout,hy.fixed,hinc,fun k hk hne ↦ hy.banned k ⟨hk,hne⟩⟩
  have hsub : (S \ {j}).ncard ≤ n / 100 :=
    (Set.ncard_le_ncard Set.diff_subset).trans hs
  have hsmall : (S \ {j}).ncard + 3 < n := by have := h.big_n; omega
  have he : Fintype.card α = n ^ 2 := by
    rw [← Fintype.card_congr (Equiv.ofBijective _ hX.1), Fintype.card_prod, h.rows, sq]
  have hb := hblocked.span h hX le_rfl hsmall (show j ∉ S \ {j} from fun hj ↦ hj.2 rfl) hj
  exact h.sparse_contra he hl (hb.trans (Nat.mul_le_mul_right n (by omega)))

lemma Setup.flex_helper (h : Large M P n d) (he : Fintype.card α = n^2)
    (hX : Layout c X) (hs : S.ncard ≤ n / 100)
    (hj : ¬ M.IsBase (col X j)) (_hk : ¬ active M X j k)
    (hl : Sparse n (face M X j k)) :
    ∃ i l, l ∉ S ∧ l ≠ j ∧ ¬ P i j ∧ ¬ P i l ∧ active M X j i ∧
      X i l ∉ face M X j k ∧ flex M X n l i := by
  by_contra hn
  have hcount : ∀ l ∉ insert j S, {i | X i l ∈ Set.univ \ face M X j k}.ncard ≤
      12 * d := by
    intro l hls
    let U := {i | P i j} ∪ {i | P i l} ∪ {i | ¬ active M X j i} ∪ {i | ¬ flex M X n l i}
    have hu : U.ncard ≤ d + d + d + 9 * d :=
      union_bound (union_bound (union_bound (h.freeze j) (h.freeze l))
        (h.inactive hX hj).le) (h.nonflex_count he hX l)
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite U)) (hu.trans (by omega))
    intro i hi
    by_contra hn'
    simp only [U, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn'
    obtain ⟨⟨⟨hfj,hfl⟩,ha⟩,hf⟩ := hn'
    exact hn ⟨i,l,fun h ↦ hls (Or.inr h),fun h ↦ hls (Or.inl h),hfj,hfl,ha,hi.2,hf⟩
  have hb := column_budget hX h.rows (Set.univ \ face M X j k) (insert j S) hcount
  have := Set.ncard_insert_le j S
  exact h.sparse_contra he hl (hb.trans (Nat.mul_le_mul_right n (by omega)))

theorem sparseTools (α ι : Type*) [Fintype α] [Fintype ι] : SparseTools α ι :=
  ⟨Setup.repair_many, Setup.flex_helper⟩

end Rota.Girth.Pivot
