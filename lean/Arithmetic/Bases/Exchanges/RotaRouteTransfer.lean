import Arithmetic.Bases.Exchanges.RotaRouteFlex

/-! # Neutral exchanges among clean completions -/

noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H W : Set α} {x y z : α}

variable [Fintype ι]
structure Moved (M : Matroid α) (c : α → ι) (p : α → β) (A : ι → ι → α)
    (P : ι → ι → Prop) (X : ι → ι → α) (i j k : ι) : Prop where
  before : Optimum M c p A P X
  after : Optimum M c p A P (turn X i j k)
  essential : ¬ active M X k i
  blocked : X i j ∈ face M X k i

variable [Fintype α] {A : ι → ι → α}

lemma Data.transfer (h : Data M c p P n d μ W) (hX : Optimum M c p A Q X)
    (hi : i ∈ outside M Q X j k) (ho : p (X i j) ∉ seen p X k) : Moved M c p A Q X i j k := by
  let Y := turn X i j k
  have hy : Layout c Y := turn_layout hX.layout _ _ _
  have hf : fixes A Q Y := turn_fixes hX.fixed hi.2.2.1 hi.2.2.2
  have hcl : Clean p Y := hX.clean.turn_clean (h.not_seen hi.2.1) ho
  have hmax := hX.max Y hy hcl hf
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
  exact ⟨hX, ⟨hy, hcl, hf, fun Z hz hc hfix ↦ (hX.max Z hz hc hfix).trans_eq he⟩, hn, hb⟩

omit [Fintype α] in
lemma Moved.span (h : Moved M c p A P X i j k) :
    M.closure (col (turn X i j k) k) = face M X k i := by
  rw [turn_col_right h.before.layout]
  exact Matroid.closure_insert_eq_of_mem_closure h.blocked

omit [Fintype α] in
lemma Moved.active_at (h : Moved M c p A P X i j k) :
    active M (turn X i j k) k i := by
  unfold active face
  rw [turn_right, turn_rest h.before.layout]
  exact h.blocked

omit [Fintype α] in
lemma Moved.defect (h : Moved M c p A P X i j k) :
    ¬ M.IsBase (col (turn X i j k) k) :=
  active_not_base h.active_at

omit [Fintype α] in
/-- If the incoming label escapes a second coordinate hyperplane, the
corresponding row becomes active in the new deficient column. -/
lemma Moved.cross (h : Moved M c p A P X i j k) (hr : r ≠ i)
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


end Rota.Girth.Route
