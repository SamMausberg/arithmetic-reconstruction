import Arithmetic.Bases.LabelledGirth.RotaGirthLocalRows
import Mathlib.Data.Finset.Max

/-!
# The local obstruction: neutral exchanges

Fix a layout of maximum total column rank among those agreeing on the
frozen cells. Exchanging an active position with an exterior label increases
one rank, so it must decrease the other by one. The resulting layout is
again optimal. This statement does not assume either column is a basis.
-/

noncomputable section
namespace Rota.Girth.Pivot

open Set Matroid
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι} {A X Y : ι → ι → α}
  {P : ι → ι → Prop} {n d a f : ℕ} {i j k l r : ι}

def cellTurn (i j k : ι) (u : ι × ι) : ι × ι :=
  (u.1, if u.1 = i then Equiv.swap j k u.2 else u.2)

def turn (X : ι → ι → α) (i j k : ι) : ι → ι → α :=
  fun r l ↦ X r (if r = i then Equiv.swap j k l else l)

lemma turn_layout (hX : Layout c X) (i j k : ι) : Layout c (turn X i j k) := by
  have he : Function.Involutive (cellTurn i j k) := by
    rintro ⟨r,l⟩
    by_cases h : r = i <;> simp [cellTurn, h]
  exact ⟨hX.1.comp he.bijective, fun _ _ ↦ hX.2 _ _⟩

lemma turn_row (h : r ≠ i) : turn X i j k r l = X r l := by simp [turn, h]

lemma turn_left (X : ι → ι → α) (i j k : ι) : turn X i j k i j = X i k := by
  simp [turn]

lemma turn_right (X : ι → ι → α) (i j k : ι) : turn X i j k i k = X i j := by
  simp [turn]

lemma turn_other (hj : l ≠ j) (hk : l ≠ k) : turn X i j k r l = X r l := by
  simp [turn, Equiv.swap_apply_of_ne_of_ne hj hk]

lemma turn_col (hj : l ≠ j) (hk : l ≠ k) : col (turn X i j k) l = col X l := by
  simp [col, turn_other hj hk]

lemma turn_rest_other (hj : l ≠ j) (hk : l ≠ k) :
    rest (turn X i j k) l r = rest X l r := by
  rw [rest, turn_col hj hk, turn_other hj hk]
  rfl

lemma rest_sub_of_eq (hY : Layout c Y) (he : ∀ r, r ≠ i → X r j = Y r j) :
    rest X j i ⊆ rest Y j i := by
  rintro _ ⟨⟨r, rfl⟩, hn⟩
  have h : r ≠ i := fun e ↦ hn (congrArg (fun u ↦ X u j) e)
  change X r j ∈ rest Y j i
  rw [he r h]
  exact mem_rest hY h _

lemma turn_rest (hX : Layout c X) (i j k l : ι) :
    rest (turn X i j k) l i = rest X l i := by
  exact le_antisymm (rest_sub_of_eq hX fun _ hr ↦ turn_row hr)
    (rest_sub_of_eq (turn_layout hX _ _ _) fun _ hr ↦ (turn_row hr).symm)

lemma turn_col_left (hX : Layout c X) (i j k : ι) :
    col (turn X i j k) j = insert (X i k) (rest X j i) := by
  rw [col_eq_insert (turn X i j k) j i, turn_left, turn_rest hX]

lemma turn_col_right (hX : Layout c X) (i j k : ι) :
    col (turn X i j k) k = insert (X i j) (rest X k i) := by
  rw [col_eq_insert (turn X i j k) k i, turn_right, turn_rest hX]

def fixes (A : ι → ι → α) (P : ι → ι → Prop) (X : ι → ι → α) : Prop :=
  ∀ r l, P r l → X r l = A r l

lemma turn_fixes (hX : fixes A P X) (hj : ¬ P i j) (hk : ¬ P i k) :
    fixes A P (turn X i j k) := by
  intro r l hrl
  by_cases hr : r = i
  · subst r
    have hlj : l ≠ j := fun e ↦ hj (e ▸ hrl)
    have hlk : l ≠ k := fun e ↦ hk (e ▸ hrl)
    rw [turn_other hlj hlk]
    exact hX _ _ hrl
  rw [turn_row hr]
  exact hX _ _ hrl

lemma fixes_movable_subset (hA : Layout c A) (hX : Layout c X) (h : fixes A P X) (j : ι) :
    movable A P j ⊆ movable X P j := by
  rintro _ ⟨r, l, rfl, hr, hl⟩
  obtain ⟨⟨s, m⟩, hm⟩ := hX.1.2 (A r l)
  change X s m = A r l at hm
  have hs : s = r := (hX.2 s m).symm.trans ((congrArg c hm).trans (hA.2 r l))
  subst s
  refine ⟨r, m, hm, hr, fun hp ↦ ?_⟩
  have he : m = l := congrArg Prod.snd (hA.1.1 (a₁ := (r,m)) (a₂ := (r,l))
    ((h r m hp).symm.trans hm))
  exact hl (he ▸ hp)

variable [Fintype ι]

def score (M : Matroid α) (X : ι → ι → α) : ℕ := ∑ j, rk M (col X j)

structure Best (M : Matroid α) (c : α → ι) (A : ι → ι → α)
    (P : ι → ι → Prop) (X : ι → ι → α) : Prop where
  layout : Layout c X
  fixed : fixes A P X
  max : ∀ Y, Layout c Y → fixes A P Y → score M Y ≤ score M X

lemma score_turn (M : Matroid α) (X : ι → ι → α) (i : ι) (hjk : j ≠ k) :
    score M (turn X i j k) + rk M (col X j) + rk M (col X k) =
      score M X + rk M (col (turn X i j k) j) + rk M (col (turn X i j k) k) := by
  let Y := turn X i j k
  have he : ∀ l,
      rk M (col Y l) + (if j = l then rk M (col X j) else 0) +
        (if k = l then rk M (col X k) else 0) =
      rk M (col X l) + (if j = l then rk M (col Y j) else 0) +
        (if k = l then rk M (col Y k) else 0) := by
    intro l
    by_cases hj : l = j
    · subst l
      simp [hjk.symm, Nat.add_comm]
    by_cases hk : l = k
    · subst l
      simp [hjk, Nat.add_comm]
    change rk M (col (turn X i j k) l) + _ + _ = _
    rw [turn_col hj hk]
    simp [Ne.symm hj, Ne.symm hk]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ ↦ he l)
  simpa only [score, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Y] using hs

variable [Fintype α]

lemma exists_best (M : Matroid α) (P : ι → ι → Prop) (hA : Layout c A) :
    ∃ X, Best M c A P X := by
  let s := Finset.univ.filter (fun Y ↦ Layout c Y ∧ fixes A P Y)
  have hA' : A ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, fun _ _ _ ↦ rfl⟩
  obtain ⟨X, hx, hmax⟩ := Finset.exists_max_image s (score M) ⟨A, hA'⟩
  exact ⟨X, (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2,
    fun Y hy hf ↦ hmax Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hf⟩)⟩

/-- Data forced by moving the defect from column `j` to `k` at row `i`. -/
structure Transfer (M : Matroid α) (c : α → ι) (A : ι → ι → α)
    (P : ι → ι → Prop) (X : ι → ι → α) (i j k : ι) : Prop where
  before : Best M c A P X
  after : Best M c A P (turn X i j k)
  essential : ¬ active M X k i
  blocked : X i j ∈ face M X k i

lemma Setup.transfer (h : Setup M P n d a f) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (hi : i ∈ outside M Q X j k) : Transfer M c A Q X i j k := by
  let Y := turn X i j k
  have hy : Layout c Y := turn_layout hX.layout _ _ _
  have hf : fixes A Q Y := turn_fixes hX.fixed hi.2.2.1 hi.2.2.2
  have hmax := hX.max Y hy hf
  have hs := score_turn M X i (h.outside_ne hi)
  have hj : rk M (col Y j) = rk M (col X j) + 1 := by
    have hr : rk M (col X j) = rk M (rest X j i) :=
      (congrArg (rk M) (col_eq_insert X j i)).trans (rank_mem hi.1)
    have ho : X i k ∉ face M X j i := (active_closure hi.1) ▸ hi.2.1
    rw [hr, turn_col_left hX.layout]
    exact rank_out (h.every _) ho
  have ht : rk M (col Y k) + 1 ≤ rk M (col X k) := by
    change score M Y + _ + _ = _ + rk M (col Y j) + rk M (col Y k) at hs
    omega
  have hn : ¬ active M X k i := by
    intro he
    have hp : rk M (col X k) = rk M (rest X k i) :=
      (congrArg (rk M) (col_eq_insert X k i)).trans (rank_mem he)
    have hlo : rk M (rest X k i) ≤ rk M (col Y k) := by
      rw [turn_col_right hX.layout, ← ENat.coe_le_coe, eRk_cast, eRk_cast]
      exact M.eRk_mono (Set.subset_insert _ _)
    omega
  have hr : rk M (col X k) = rk M (rest X k i) + 1 :=
    (congrArg (rk M) (col_eq_insert X k i)).trans (rank_out (h.every _) hn)
  have hb : X i j ∈ face M X k i := by
    by_contra ho
    have he : rk M (col Y k) = rk M (rest X k i) + 1 :=
      (congrArg (rk M) (turn_col_right hX.layout i j k)).trans (rank_out (h.every _) ho)
    omega
  have hr' : rk M (col Y k) = rk M (rest X k i) :=
    (congrArg (rk M) (turn_col_right hX.layout i j k)).trans (rank_mem hb)
  have he : score M X = score M Y := by
    change score M Y + _ + _ = _ + rk M (col Y j) + rk M (col Y k) at hs
    omega
  exact ⟨hX, ⟨hy, hf, fun Z hz hfix ↦ (hX.max Z hz hfix).trans_eq he⟩, hn, hb⟩

omit [Fintype α] in
lemma Transfer.span (h : Transfer M c A P X i j k) :
    M.closure (col (turn X i j k) k) = face M X k i := by
  rw [turn_col_right h.before.layout]
  exact Matroid.closure_insert_eq_of_mem_closure h.blocked

omit [Fintype α] in
lemma Transfer.active_at (h : Transfer M c A P X i j k) :
    active M (turn X i j k) k i := by
  unfold active face
  rw [turn_right, turn_rest h.before.layout]
  exact h.blocked

omit [Fintype α] in
lemma Transfer.defect (h : Transfer M c A P X i j k) :
    ¬ M.IsBase (col (turn X i j k) k) :=
  active_not_base h.active_at

omit [Fintype α] in
/-- If the incoming label escapes a second coordinate hyperplane, the
corresponding row becomes active in the new deficient column. -/
lemma Transfer.cross (h : Transfer M c A P X i j k) (hr : r ≠ i)
    (ho : X i j ∉ face M X k r) : active M (turn X i j k) k r := by
  let U := rest X k i \ {X r k}
  have hu : U ⊆ rest X k r := fun _ hu ↦ ⟨(rest_sub X k i) hu.1, hu.2⟩
  have hn : X i j ∉ M.closure U := fun he ↦ ho (M.closure_mono hu he)
  have hsu : rest X k i ⊆ insert (X r k) U := by
    intro x hx
    by_cases he : x = X r k
    · exact Or.inl he
    exact Or.inr ⟨hx, he⟩
  have hm := Matroid.mem_closure_insert hn (M.closure_mono hsu h.blocked)
  unfold active face rest
  rw [turn_row hr, turn_col_right h.before.layout]
  have ne : X i j ≠ X r k := by
    intro he
    have heq : i = r := congrArg Prod.fst
      (h.before.layout.1.1 (a₁ := (i,j)) (a₂ := (r,k)) he)
    exact hr heq.symm
  rw [← Set.insert_diff_singleton_comm ne]
  exact hm

lemma Setup.base_of_many (h : Setup M P n d a f) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (hq : d ≤ (outside M Q X j k).ncard) : M.IsBase (col X k) := by
  by_contra hb
  have hsub : outside M Q X j k ⊆ {i | ¬ active M X k i} :=
    fun _ hi ↦ (h.transfer hX hi).essential
  exact (h.inactive hX.layout hb).not_ge (hq.trans (Set.ncard_le_ncard hsub))

end Rota.Girth.Pivot
