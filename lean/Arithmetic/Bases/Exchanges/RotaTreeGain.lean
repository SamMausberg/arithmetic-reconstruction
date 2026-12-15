import Arithmetic.Bases.Exchanges.RotaTreeData
import Arithmetic.Bases.LabelledGirth.RotaGirthReachGeometry

/-!
# Entering a column through a redundant entry
-/
noncomputable section
namespace Rota.Girth.Pivot
open Set Matroid
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l r : ι} {S A B T E : Set ι} {H : Set α} {z : α}

/-- If the replacement stays in the old span after deletion,
every other position which is still indispensable has a smaller face. -/
lemma Apart.retain (h : Apart Y Z j i) (hY : Layout c Y) (hZ : Layout c Z)
    (hz : Z i j ∈ face M Y j i) (hn : ¬ active M Z j k) :
    Z i j ∈ face M Y j k ∧ face M Z j k ⊆ face M Y j k := by
  by_cases he : k = i
  · subst k
    unfold face
    rw [h.rest_eq hY hZ]
    exact ⟨hz,Set.Subset.rfl⟩
  let U := rest Y j i \ {Y k j}
  have hU : U ⊆ rest Y j k := fun _ hu => ⟨rest_sub _ _ _ hu.1,hu.2⟩
  have heq : insert (Y k j) U = rest Y j i := by
    ext x
    by_cases hx : x = Y k j
    · subst x
      simp [mem_rest hY he]
    simp [U,hx]
  have hn' : Y k j ∉ M.closure (insert (Z i j) U) := by
    unfold active at hn
    rw [h k he,h.other_face hY hZ he] at hn
    exact hn
  have hw : Z i j ∈ M.closure U := by
    by_contra hw
    exact hn' (Matroid.mem_closure_insert hw (heq.symm ▸
      (show Z i j ∈ M.closure (rest Y j i) from hz)))
  refine ⟨M.closure_mono hU hw,?_⟩
  rw [h.other_face hY hZ he, Matroid.closure_insert_eq_of_mem_closure hw]
  exact M.closure_mono hU

inductive Gain (M : Matroid α) (Y Z : ι → ι → α) (j : ι) (T : Set ι) : Prop
  | increase : rk M (col Y j) < rk M (col Z j) → Gain M Y Z j T
  | expose : rk M (col Y j) = rk M (col Z j) →
      M.closure (col Z j) = M.closure (col Y j) →
      (∃ k ∈ T, active M Z j k) →
      (∀ k ∈ T, ¬ active M Z j k → face M Z j k ⊆ face M Y j k) →
      Gain M Y Z j T

variable [Fintype α] [Fintype ι]

omit [Fintype α] in
lemma Boundary.every (h : Boundary M c P X n) (x : α) : x ∈ M.E := by
  rw [h.ground]; exact Set.mem_univ _

lemma Boundary.gain (h : Boundary M c P X n) (hY : Layout c Y) (ha : active M Y j i)
    (hgoal : Aim M Y j T H) (ho : Y i l ∉ H) :
    Gain M Y (turn Y i j l) j T := by
  let Z := turn Y i j l
  have hZ : Layout c Z := turn_layout hY i j l
  have hap : Apart Y Z j i := fun _ hr => turn_row hr
  by_cases hz : Y i l ∈ face M Y j i
  · have hm : Z i j ∈ face M Y j i := by rw [show Z i j = Y i l from turn_left _ _ _ _]; exact hz
    have hsp := (hap.span_eq hY hZ hm).trans (active_closure ha).symm
    refine Gain.expose ?_ hsp ?_ (fun _ _ hn => (hap.retain hY hZ hm hn).2)
    · simpa only [rk_closure] using (congrArg (rk M) hsp).symm
    rcases hgoal with hs | ⟨k,hk,hface⟩
    · exact (ho (hs ((active_closure ha).symm ▸ hz))).elim
    refine ⟨k,hk,by_contradiction ?_⟩
    intro hn
    have hy := hface (hap.retain hY hZ hm hn).1
    rw [show Z i j = Y i l from turn_left _ _ _ _] at hy
    exact ho hy
  · apply Gain.increase
    have hr : rk M (col Y j) = rk M (rest Y j i) :=
      (congrArg (rk M) (col_eq_insert _ _ _)).trans (rank_mem ha)
    rw [hr,turn_col_left hY,rank_out (h.every _) hz]
    exact Nat.lt_succ_self _

structure Loss (M : Matroid α) (Y Z : ι → ι → α) (l i : ι) : Prop where
  minus : rk M (col Z l) + 1 = rk M (col Y l)
  essential : ¬ active M Y l i
  defect : ¬ M.IsBase (col Z l)
  span : M.closure (col Z l) = face M Y l i
  anchored : Anchor M Y Z l

lemma Boundary.loss (h : Boundary M c P X n) (hY : Layout c Y)
    (hl : rk M (col (turn Y i j l) l) < rk M (col Y l)) :
    Loss M Y (turn Y i j l) l i := by
  let Z := turn Y i j l
  have hZ : Layout c Z := turn_layout hY i j l
  have hap : Apart Y Z l i := fun _ hr => turn_row hr
  have ha : ¬ active M Y l i := by
    intro ha
    have he : rk M (col Y l) = rk M (rest Y l i) :=
      (congrArg (rk M) (col_eq_insert _ _ _)).trans (rank_mem ha)
    rw [he,turn_col_right hY] at hl
    exact hl.not_ge (rk_mono M (Set.subset_insert _ _))
  have he : rk M (col Y l) = rk M (rest Y l i)+1 :=
    (congrArg (rk M) (col_eq_insert _ _ _)).trans (rank_out (h.every _) ha)
  have hz : Z i l ∈ face M Y l i := by
    rw [show Z i l = Y i j from turn_right _ _ _ _]
    by_contra ho
    rw [he,turn_col_right hY,rank_out (h.every _) ho] at hl
    exact lt_irrefl _ hl
  have hz' : active M Z l i := by
    rw [active,face,hap.rest_eq hY hZ]
    exact hz
  have hsp := hap.span_eq hY hZ hz
  refine ⟨?_,ha,active_not_base hz',hsp,fun k hk => ?_⟩
  · have hq : rk M (col Z l) = rk M (rest Y l i) := by
      simpa only [face,rk_closure] using congrArg (rk M) hsp
    exact (congrArg (·+1) hq).trans he.symm
  · simpa only [Set.inter_univ] using
      hap.pull hY hZ h.ground ha (K:=Set.univ) (Or.inl hz) hk

end Rota.Girth.Pivot
