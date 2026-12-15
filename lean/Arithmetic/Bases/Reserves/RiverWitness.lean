import Arithmetic.Bases.Reserves.RiverTriangle

/-! # Defects supported on a set of marked columns

A witness may rearrange the marked columns. A transfer to any untouched
column creates a new witness at the cost of marking that column. The
bound on available positions is simultaneous over *all* witnesses.
-/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Pivot
open scoped Classical
variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {A X Y : ι → ι → α} {P : ι → ι → Prop} {n d f : ℕ} {i j k l m r : ι}
  {U W : Set ι}

structure Witness (M : Matroid α) (c : α → ι) (A : ι → ι → α)
    (P : ι → ι → Prop) (X : ι → ι → α) (U : Set ι) (Y : ι → ι → α) (j : ι) : Prop where
  best : Best M c A P Y
  mark : j ∈ U
  bad : ¬ M.IsBase (col Y j)
  untouched : ∀ k, k ∉ U → ∀ r, Y r k = X r k

omit [Fintype α] in
lemma Witness.mono (h : Witness M c A P X U Y j) (hu : U ⊆ W) :
    Witness M c A P X W Y j :=
  ⟨h.best,hu h.mark,h.bad,fun k hk ↦ h.untouched k (fun hm ↦ hk (hu hm))⟩

omit [Fintype α] in
lemma Witness.col_eq (h : Witness M c A P X U Y j) (hk : k ∉ U) :
    col Y k = col X k := by simp only [col,h.untouched k hk]

omit [Fintype α] in
lemma Witness.face_eq (h : Witness M c A P X U Y j) (hk : k ∉ U) (i : ι) :
    face M Y k i = face M X k i := by
  rw [face,face,rest,rest,h.col_eq hk,h.untouched k hk]

lemma Witness.next (h : Witness M c A P X U Y j) (s : Space M P n d f)
    (hi : i ∈ outside M P Y j k) :
    Witness M c A P X (insert k U) (turn Y i j k) k := by
  have t := s.transfer h.best hi
  refine ⟨t.after,mem_insert _ _,t.defect,?_⟩
  intro l hl r
  have hlu : l ∉ U := fun he ↦ hl (Or.inr he)
  have hlj : l ≠ j := fun he ↦ hlu (he.symm ▸ h.mark)
  have hlk : l ≠ k := fun he ↦ hl (Or.inl he)
  rw [turn_other hlj hlk,h.untouched l hlu]

def tests (M : Matroid α) (c : α → ι) (A : ι → ι → α)
    (P : ι → ι → Prop) (X : ι → ι → α) (U : Set ι) (k : ι) : Set ι :=
  {i | ∃ Y j, Witness M c A P X U Y j ∧ i ∈ outside M P Y j k}

lemma Space.test_essential (s : Space M P n d f) (hk : k ∉ U)
    (hi : i ∈ tests M c A P X U k) : ¬ active M X k i := by
  obtain ⟨Y,j,hY,ho⟩ := hi
  have h := (s.transfer hY.best ho).essential
  rw [active,hY.face_eq hk,hY.untouched k hk] at h
  exact h

lemma Space.test_bound (s : Space M P n d f) (hX : Layout c X)
    (hU : U.ncard ≤ 2*d+1) (hk : k ∉ U) :
    (tests M c A P X U k).ncard ≤ 2*d := by
  let B := tests M c A P X U k
  by_cases hq : B.ncard < d
  · exact hq.le.trans (by omega)
  have hb : M.IsBase (col X k) := by
    by_contra hn
    have hsub : B ⊆ {i | ¬ active M X k i} := fun _ hi ↦ s.test_essential hk hi
    exact hq ((Set.ncard_le_ncard hsub).trans_lt (s.inactive hX hn))
  obtain ⟨m,hm⟩ : ∃ m, m ∉ insert k U := by
    by_contra! h
    have hh := (Set.ncard_le_ncard (show univ ⊆ insert k U from fun x _ ↦ h x)).trans
      (ncard_insert_le _ _)
    rw [ncard_univ,Nat.card_eq_fintype_card,s.rows] at hh
    have := s.size.big
    have := s.size.dpos
    omega
  have hmk : m ≠ k := fun he ↦ hm (Or.inl he)
  have hmu : m ∉ U := fun he ↦ hm (Or.inr he)
  let R := fun i ↦ {r | X r m ∈ face M X k i}
  have hcol : ∀ r, {i | r ∈ R i}.ncard ≤ d :=
    fun r ↦ s.omissions hb (layout_notMem hX hmk r)
  have hrow : ∀ i ∈ B, Fintype.card ι ≤ 5*d+2*f+(R i).ncard := by
    rintro i ⟨Y,j,hY,ho⟩
    have hmj : m ≠ j := fun he ↦ hmu (he.symm ▸ hY.mark)
    have h := s.one_untouched hY.best hmj hmk ho
    simp only [hY.untouched m hmu,hY.face_eq hk] at h
    exact h
  have hg := grid B R hrow hcol
  rw [s.rows] at hg
  have hsmall : 2*(5*d+2*f) ≤ n := by
    have := s.size.big
    have := s.size.small
    omega
  have hp : 0 < n := by have := s.size.big; have := s.size.dpos; omega
  change B.ncard ≤ 2*d
  apply Nat.le_of_mul_le_mul_right (c:=n) _ hp
  nlinarith only [hg,Nat.mul_le_mul_left B.ncard hsmall]

end Rota.Girth.River
