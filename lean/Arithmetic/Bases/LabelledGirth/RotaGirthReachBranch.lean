import Arithmetic.Bases.LabelledGirth.RotaGirthReachState

/-!
# The two outcomes of an attempted exchange

After bringing in an exterior label, ask whether one can restore the
donor's rank contribution without disturbing the receiving column.
If this is impossible, the donor has become a new blocked defect.
Otherwise local maximality implies that the original position was
inactive. The old column remains deficient in a new span.
-/

noncomputable section
namespace Rota.Girth.Pivot

open Set Matroid

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {X Z : ι → ι → α} {P : ι → ι → Prop} {n d T t : ℕ} {i j k : ι}

omit [Fintype α] in
lemma Setup.base_rank (h : Large M P n d) {J : Set α} (hb : M.IsBase J) :
    rk M J = n := by
  rw [← rk_closure, hb.closure_eq, h.ground, h.rank]

namespace Watch

variable (s : Watch M c P X n d T t j)

/-- The score comparison is exactly the requirement that all loss
in the donor column can be compensated elsewhere. -/
def canRestore (i k : ι) : Prop :=
  ∃ (Z : ι → ι → α) (V : Set ι),
    Move c P (turn s.Y i j k) (insert j s.E) Z V ∧
    V.ncard ≤ budget T (t+1) ∧
    score M (turn s.Y i j k) + rk M (col s.Y k) ≤
      score M Z + rk M (col (turn s.Y i j k) k)

lemma no_restore (hc : ¬ s.canRestore i k) :
    ¬ active M s.Y k i ∧ s.Y i j ∈ face M s.Y k i ∧
      Blocked M c P (turn s.Y i j k) (insert j s.E) (budget T (t+1)) := by
  let B := turn s.Y i j k
  have hlo : rk M (rest s.Y k i) ≤ rk M (col B k) := by
    rw [turn_col_right s.layout]
    exact rk_mono _ (Set.subset_insert _ _)
  have hlt : rk M (col B k) < rk M (col s.Y k) := by
    by_contra! he
    exact hc ⟨B, ∅, Move.id (turn_layout s.layout _ _ _) _ _, by simp,
      Nat.add_le_add_left he _⟩
  have hi : ¬ active M s.Y k i := by
    intro ha
    have he : rk M (col s.Y k) = rk M (rest s.Y k i) :=
      (congrArg (rk M) (col_eq_insert s.Y k i)).trans (rank_mem ha)
    omega
  have he : rk M (col s.Y k) = rk M (rest s.Y k i) + 1 :=
    (congrArg (rk M) (col_eq_insert s.Y k i)).trans
      (rank_out (s.frame.setup.every _) hi)
  refine ⟨hi, ?_, ?_⟩
  · by_contra hn
    have hEq : rk M (col B k) = rk M (rest s.Y k i) + 1 :=
      (congrArg (rk M) (turn_col_right s.layout i j k)).trans
        (rank_out (s.frame.setup.every _) hn)
    omega
  intro Z V hm hv
  by_contra! hinc
  apply hc
  refine ⟨Z,V,hm,hv,?_⟩
  change score M B < score M Z at hinc
  change score M B + _ ≤ _ + rk M (col B k)
  omega

lemma restored (ht : t < T) (hk : k ∉ s.U) (hfj : ¬ P i j) (hfk : ¬ P i k)
    (ho : s.Y i k ∉ s.H) (hc : s.canRestore i k) :
    ¬ active M s.Y j i ∧
    ∃ (Z : ι → ι → α) (V : Set ι), Move c P s.Y s.E Z V ∧
      V.ncard + budget T (t+1) ≤ budget T t ∧
      Blocked M c P Z s.E (budget T (t+1)) ∧
      ¬ M.IsBase (col Z j) ∧ Apart s.Y Z j i ∧ Z i j = s.Y i k := by
  obtain ⟨Z,V,hz,hv,hscore⟩ := hc
  let B := turn s.Y i j k
  have he : k ∉ s.E := fun hm ↦ hk (s.excluded hm)
  have hm : Move c P s.Y s.E Z ({j,k} ∪ V) :=
    (Move.swap s.layout hfj hfk s.allowed he).chain
      (hz.shrink (Set.subset_insert _ _))
  have hsz : ({j,k} ∪ V).ncard + budget T (t+1) ≤ budget T t := by
    have h₁ := Set.ncard_insert_le j {k}
    have h₂ := Set.ncard_singleton k
    have h₃ := Set.ncard_union_le {j,k} V
    rw [budget_step ht]
    omega
  have hs := s.localMax _ _ hm (by omega)
  have hsm := score_turn M s.Y i (s.fresh_ne hk).symm
  have ho' : s.Y i k ∉ face M s.Y j i := fun hh ↦
    ho (M.closure_mono (rest_sub _ _ _) hh)
  have hr : rk M (col B j) = rk M (rest s.Y j i) + 1 :=
    (congrArg (rk M) (turn_col_left s.layout i j k)).trans
      (rank_out (s.frame.setup.every _) ho')
  change score M B + _ ≤ _ + rk M (col B k) at hscore
  change score M B + _ + _ = _ + rk M (col B j) + rk M (col B k) at hsm
  have hi : ¬ active M s.Y j i := by
    intro ha
    have heq : rk M (col s.Y j) = rk M (rest s.Y j i) :=
      (congrArg (rk M) (col_eq_insert s.Y j i)).trans (rank_mem ha)
    omega
  have hrj : rk M (col s.Y j) = rk M (rest s.Y j i) + 1 :=
    (congrArg (rk M) (col_eq_insert s.Y j i)).trans
      (rank_out (s.frame.setup.every _) hi)
  have hstay : ∀ l, Z l j = B l j := hz.banned _ (Or.inl rfl)
  have h1 : col Z j = col B j := by simp only [col, hstay]
  have h2 : ¬ M.IsBase (col Z j) := by
    intro hb
    rw [h1] at hb
    have := s.frame.setup.base_rank hb
    have := s.frame.setup.rank_lt s.layout s.defect
    omega
  have hq : score M s.Y = score M Z := by omega
  exact ⟨hi, Z, _, hm, hsz, s.localMax.next hm hq hsz, h2,
    fun l hl ↦ (hstay l).trans (turn_row hl), (hstay i).trans (turn_left _ _ _ _)⟩

end Watch
end Rota.Girth.Pivot
