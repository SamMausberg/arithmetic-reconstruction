import Arithmetic.Bases.Exchanges.RotaTreePrepTriangle

/-!
# Local repairs with prescribed entries

A sparse defect admits a score improvement outside a protected set of
columns. In the same way a sparse coordinate face admits a flexible
external helper. These are the two local conditions used in a request tree.
-/

noncomputable section
namespace Rota.Girth.Pivot
open Set Matroid
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι]
  {n d : ℕ} {M : Matroid α} {P : ι → ι → Prop} {c : α → ι}
  {X : ι → ι → α} {j k l : ι} {S : Set ι}

omit [Fintype α] in
lemma Prepared.light_column (h : Prepared M X P n d) (hX : Layout c X)
    {H : Set α} (hs : Sparse n H) {U : Set ι} (hu : 2*U.ncard ≤ n) :
    ∃ l ∉ U, 4 * {i | X i l ∈ H}.ncard ≤ n := by
  by_contra hn
  have hl : ∀ l, n ≤ (if l ∈ U then n else 0) + 4 * {i | X i l ∈ H}.ncard := by
    intro l
    by_cases hl : l ∈ U
    · simp [hl]
    have he : n < 4 * {i | X i l ∈ H}.ncard := lt_of_not_ge (fun hle ↦ hn ⟨l,hl,hle⟩)
    simpa [hl] using he.le
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ hl l)
  rw [Finset.sum_const, Finset.card_univ, h.rows, smul_eq_mul, Finset.sum_add_distrib,
    sum_if_mem, ← Finset.mul_sum, sum_positions hX] at hsum
  unfold Sparse at hs
  nlinarith only [hs, hsum, Nat.mul_le_mul_right n hu]

lemma Prepared.many_common (h : Prepared M X P n d) (hX : Layout c X)
    (hj : ¬ M.IsBase (col X j))
    (hk : 4 * {i | X i k ∈ M.closure (col X j)}.ncard ≤ n)
    (hl : 4 * {i | X i l ∈ M.closure (col X j)}.ncard ≤ n)
    {Q : ι → ι → Prop} (hQj : {i | Q i j}.ncard ≤ 2*d)
    (hQk : {i | Q i k}.ncard ≤ 2*d) (hQl : {i | Q i l}.ncard ≤ 2*d) :
    3 * d < (outside M Q X j k ∩ outside M Q X j l).ncard := by
  let W := {i | Q i j} ∪ {i | Q i k} ∪ {i | Q i l} ∪ {i | ¬ active M X j i}
  let B := {i | X i k ∈ M.closure (col X j)} ∪ {i | X i l ∈ M.closure (col X j)}
  let S := outside M Q X j k ∩ outside M Q X j l
  have hw : W.ncard ≤ 2*d + 2*d + 2*d + d :=
    union_bound (union_bound (union_bound hQj hQk) hQl) (h.inactive hX hj).le
  have hb : 4 * B.ncard ≤ n + n := by
    apply le_trans (Nat.mul_le_mul_left 4 (Set.ncard_union_le _ _))
    rw [Nat.mul_add]
    exact Nat.add_le_add hk hl
  have hc : Fintype.card ι ≤ (W ∪ B).ncard + S.ncard := by
    refine cover _ _ ?_
    intro i
    by_cases hi : i ∈ W ∪ B
    · exact Or.inl hi
    simp only [W, B, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hi
    obtain ⟨⟨⟨⟨hj', hk'⟩, hl'⟩, ha⟩, hxk, hxl⟩ := hi
    exact Or.inr ⟨⟨ha, hxk, hj', hk'⟩, ha, hxl, hj', hl'⟩
  rw [h.rows] at hc
  have hb' := Set.ncard_union_le W B
  have := h.size.nbig
  have := h.size.dpos
  change 3 * d < S.ncard
  omega

lemma Prepared.repair_many (h : Prepared M X P n d) (hX : Layout c X) (hs : S.ncard ≤ n / 100)
    (hj : ¬ M.IsBase (col X j)) (hl : Sparse n (M.closure (col X j))) :
    ∃ Y, Layout c Y ∧ fixes X P Y ∧ score M X < score M Y ∧
      ∀ k ∈ S, k ≠ j → ∀ i, Y i k = X i k := by
  have he : 2*(insert j S).ncard + 2 ≤ n := by
    have := Set.ncard_insert_le j S
    have := h.big_n
    omega
  obtain ⟨u, hue, hu⟩ := h.light_column hX hl (U := insert j S) (by omega)
  obtain ⟨v, hve, hv⟩ := h.light_column hX hl (U := insert u (insert j S))
    (by have := Set.ncard_insert_le u (insert j S); omega)
  let Q := fun i l ↦ P i l ∨ (l ∈ S ∧ l ≠ j)
  have hQ (k : ι) (hk : k ∈ S → k = j) : {i | Q i k}.ncard ≤ 2*d := by
    exact (Set.ncard_le_ncard fun _ hi ↦ Or.elim hi id fun h' ↦
      (h'.2 (hk h'.1)).elim).trans (h.freeze k)
  by_contra hn
  have hx : Best M c X Q X := by
    refine ⟨hX, fun _ _ _ ↦ rfl, ?_⟩
    intro Y hy hf
    by_contra! hinc
    exact hn ⟨Y, hy, fun i l hp ↦ hf _ _ (Or.inl hp), hinc,
      fun l hl hlj i ↦ hf i l (Or.inr ⟨hl,hlj⟩)⟩
  have hqu := hQ u (fun hu ↦ (hue (Or.inr hu)).elim)
  have hqv := hQ v (fun hv ↦ (hve (Or.inr (Or.inr hv))).elim)
  have huv : u ≠ v := fun e ↦ hve (Or.inl e.symm)
  have hhigh := h.many_common hX hj hu hv (hQ j (fun _ ↦ rfl)) hqu hqv
  exact hhigh.not_ge (h.common_on hx j huv (fun _ _ ↦ Or.inl) hqu hqv)

private lemma Prepared.sparse_contra (h : Prepared M X P n d) {H : Set α}
    (he : Fintype.card α = n ^ 2) (hs : Sparse n H)
    (hb : (Set.univ \ H).ncard ≤ (n / 100 + 1 + 14 * d) * n) : False := by
  have hc := Set.ncard_diff_add_ncard_of_subset (Set.subset_univ H)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, he] at hc
  have hlo : 2 * (n / 100 + 1 + 14 * d) ≤ n := by
    have := h.size.nbig
    have := h.big_n
    omega
  unfold Sparse at hs
  nlinarith only [hs, hc, hb, Nat.mul_le_mul_right n hlo]

lemma Prepared.flex_helper (h : Prepared M X P n d) (he : Fintype.card α = n^2)
    (hX : Layout c X) (hs : S.ncard ≤ n / 100)
    (hj : ¬ M.IsBase (col X j)) (_hk : ¬ active M X j k)
    (hl : Sparse n (face M X j k)) :
    ∃ i l, l ∉ S ∧ l ≠ j ∧ ¬ P i j ∧ ¬ P i l ∧ active M X j i ∧
      X i l ∉ face M X j k ∧ flex M X n l i := by
  by_contra hn
  have hcount : ∀ l ∉ insert j S, {i | X i l ∈ Set.univ \ face M X j k}.ncard ≤
      14 * d := by
    intro l hls
    let U := {i | P i j} ∪ {i | P i l} ∪ {i | ¬ active M X j i} ∪ {i | ¬ flex M X n l i}
    have hu : U.ncard ≤ 2*d + 2*d + d + 9 * d :=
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

theorem Prepared.boundary (h : Prepared M X P n d) (he : Fintype.card α = n^2) :
    Boundary M c P X n := by
  refine ⟨h.ground, ?_, ?_⟩
  · intro Y j S hy hf
    exact (h.update hf).repair_many hy
  · intro Y j k S hy hf
    exact (h.update hf).flex_helper he hy

end Rota.Girth.Pivot
