import Arithmetic.Bases.Reserves.RiverDemand

/-!
# Improving a sparse defect while protecting the request tree

In the four-column obstruction we now allow four times the girth deficit
for the possible transfers. At most one sixth of the columns are reserved.
-/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
    {X Y : ι → ι → α} {P : ι → ι → Prop} {n d r : ℕ} {j k : ι} {S E : Set ι}

lemma Broad.blocked (h : Broad M P n d) (hb : Blocked M c P X E r) (hX : Layout c X)
    (hr : 4 ≤ r) (hsize : E.ncard + 3 < n) (hjE : j ∉ E) (hkE : k ∉ E) :
    (outside M P X j k).ncard ≤ 4 * d := by
  obtain ⟨m,hmE,hmj,hmk,-⟩ := enough_columns h.rows hsize j k k
  obtain ⟨l,hlE,hlj,hlk,hlm⟩ := enough_columns h.rows hsize j k m
  let U : Set ι := {j,k,l,m}
  let Q := fun i z ↦ P i z ∨ z ∉ U
  have hu : U.ncard ≤ r := by
    have := Set.ncard_insert_le j {k,l,m}
    have := Set.ncard_insert_le k {l,m}
    have := Set.ncard_insert_le l {m}
    have := Set.ncard_singleton m
    change ({j,k,l,m} : Set ι).ncard ≤ r
    omega
  have ht : Best M c X Q X := by
    refine hb.best_on hX hu ?_
    intro z hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hQ : ∀ z ∈ U, {i | Q i z}.ncard ≤ d := by
    intro z hz
    simpa [Q, hz] using h.freeze z
  have hc := h.toSpace.first_on ht (hQ k (by simp [U])) (hQ l (by simp [U]))
    (hQ m (by simp [U])) hmj hmk hlj hlk hlm
  simpa only [outside, Q, show j ∈ U by simp [U], show k ∈ U by simp [U],
    not_true, or_false] using hc

lemma Broad.span (h : Broad M P n d) (hb : Blocked M c P X E r) (hX : Layout c X)
    (hr : 4 ≤ r) (hsize : E.ncard + 3 < n) (hjE : j ∉ E)
    (hj : ¬ M.IsBase (col X j)) :
    (Set.univ \ M.closure (col X j)).ncard ≤ (E.ncard + 7 * d) * n := by
  refine column_budget hX h.rows _ E ?_
  intro k hk
  let S := {i | ¬ active M X j i} ∪ {i | P i j} ∪ {i | P i k} ∪ outside M P X j k
  have hs : S.ncard ≤ d + d + d + 4 * d :=
    union_bound (union_bound (union_bound (h.toSpace.inactive hX hj).le (h.freeze j)) (h.freeze k))
      (h.blocked hb hX hr hsize hjE hk)
  apply le_trans _ (hs.trans (show d + d + d + 4 * d ≤ 7 * d by omega))
  refine Set.ncard_le_ncard ?_
  intro i hi
  by_cases ha : active M X j i
  · by_cases hj' : P i j
    · exact Or.inl (Or.inl (Or.inr hj'))
    by_cases hk' : P i k
    · exact Or.inl (Or.inr hk')
    exact Or.inr ⟨ha, hi.2, hj', hk'⟩
  exact Or.inl (Or.inl (Or.inl ha))

private lemma Broad.sparse_contra (h : Broad M P n d) {H : Set α}
    (he : Fintype.card α = n ^ 2) (hs : Thin n H)
    (hb : (Set.univ \ H).ncard ≤ (n / 6 + 1 + 13 * d) * n) : False := by
  have hc := Set.ncard_diff_add_ncard_of_subset (Set.subset_univ H)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, he] at hc
  have hlo : 5 * (n / 6 + 1 + 13 * d) ≤ 2*n := by
    have := h.many
    have := h.large
    omega
  unfold Thin at hs
  nlinarith only [hs, hc, hb, Nat.mul_le_mul_right n hlo]

lemma Broad.repair_many (h : Broad M P n d) (hX : Layout c X) (hs : S.ncard ≤ n / 6)
    (hj : ¬ M.IsBase (col X j)) (hl : Thin n (M.closure (col X j))) :
    ∃ Y, Layout c Y ∧ fixes X P Y ∧ score M X < score M Y ∧
      ∀ k ∈ S, k ≠ j → ∀ i, Y i k = X i k := by
  by_contra hn
  have hblocked : Blocked M c P X (S \ {j}) 4 := by
    intro Y U hy _
    by_contra! hinc
    exact hn ⟨Y,hy.layout,hy.fixed,hinc,fun k hk hne ↦ hy.banned k ⟨hk,hne⟩⟩
  have hsub : (S \ {j}).ncard ≤ n / 6 :=
    (Set.ncard_le_ncard Set.diff_subset).trans hs
  have hsmall : (S \ {j}).ncard + 3 < n := by have := h.large; omega
  have he : Fintype.card α = n ^ 2 := by
    rw [← Fintype.card_congr (Equiv.ofBijective _ hX.1), Fintype.card_prod, h.rows, sq]
  have hb := h.span hblocked hX le_rfl hsmall (show j ∉ S \ {j} from fun hj ↦ hj.2 rfl) hj
  exact h.sparse_contra he hl (hb.trans (Nat.mul_le_mul_right n (by omega)))

lemma Broad.flex_helper (h : Broad M P n d) (he : Fintype.card α = n^2)
    (hX : Layout c X) (hs : S.ncard ≤ n / 6)
    (hj : ¬ M.IsBase (col X j)) (_hk : ¬ active M X j k)
    (hl : Thin n (face M X j k)) :
    ∃ i l, l ∉ S ∧ l ≠ j ∧ ¬ P i j ∧ ¬ P i l ∧ active M X j i ∧
      X i l ∉ face M X j k ∧ flex M X n l i := by
  by_contra hn
  have hcount : ∀ l ∉ insert j S, {i | X i l ∈ Set.univ \ face M X j k}.ncard ≤
      13 * d := by
    intro l hls
    let U := {i | P i j} ∪ {i | P i l} ∪ {i | ¬ active M X j i} ∪ {i | ¬ flex M X n l i}
    have hu : U.ncard ≤ d + d + d + 10 * d :=
      union_bound (union_bound (union_bound (h.freeze j) (h.freeze l))
        (h.toSpace.inactive hX hj).le) (h.nonflex hX l)
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite U)) (hu.trans (by omega))
    intro i hi
    by_contra hn'
    simp only [U, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn'
    obtain ⟨⟨⟨hfj,hfl⟩,ha⟩,hf⟩ := hn'
    exact hn ⟨i,l,fun h ↦ hls (Or.inr h),fun h ↦ hls (Or.inl h),hfj,hfl,ha,hi.2,hf⟩
  have hb := column_budget hX h.rows (Set.univ \ face M X j k) (insert j S) hcount
  have := Set.ncard_insert_le j S
  exact h.sparse_contra he hl (hb.trans (Nat.mul_le_mul_right n (by omega)))


lemma Broad.boundary (h : Broad M P n d) (c : α → ι) (X : ι → ι → α) :
    Boundary M c P X n := by
  refine ⟨h.ground,?_,?_⟩
  · intro Y j S hy _ hs hd hl
    exact h.repair_many hy (by omega) hd (thin_of_sparse hl)
  · intro Y j k S hy _ hs hd hk hl
    exact h.flex_helper h.labels hy (by omega) hd hk (thin_of_sparse hl)

end Rota.Girth.River
