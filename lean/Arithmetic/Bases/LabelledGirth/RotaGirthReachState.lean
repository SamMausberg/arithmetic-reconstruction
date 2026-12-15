import Arithmetic.Bases.LabelledGirth.RotaGirthReachGeometry

/-!
# Bounded exploration of locally optimal layouts

A state has a deficient column, a set of columns already visited, and a
subset excluded from improvements. On transferring the defect the old
column is excluded. On keeping the same deficient column, an auxiliary
set records the loss in comparing its coordinate spans with the original
ones. The budget is measured in columns, not individual exchanges.
-/

noncomputable section
namespace Rota.Girth.Pivot

open Set Matroid

def budget (T t : ℕ) : ℕ := 6 * 2 ^ (T - t) - 2

def spanCost (n d T : ℕ) : ℕ := (T + 6 * d) * n

lemma budget_min (T t : ℕ) : 4 ≤ budget T t := by
  have : 1 ≤ 2 ^ (T-t) := Nat.one_le_pow _ _ (by decide)
  unfold budget
  omega

lemma budget_init (T : ℕ) : 1 + budget T 0 ≤ 2 ^ (T+3) := by
  rw [budget, Nat.sub_zero, pow_add]
  change 1 + (6 * 2 ^ T - 2) ≤ 2 ^ T * 8
  have : 1 ≤ 2 ^ T := Nat.one_le_pow _ _ (by decide)
  omega

lemma budget_step {T t : ℕ} (ht : t < T) : budget T t = 2 * budget T (t+1) + 2 := by
  have he : T - t = T - (t+1) + 1 := by omega
  have := budget_min T (t+1)
  unfold budget at *
  rw [he, pow_succ]
  omega

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {A X Y : ι → ι → α} {P : ι → ι → Prop} {n d T t : ℕ} {i j k : ι}

structure Frame (M : Matroid α) (c : α → ι) (P : ι → ι → Prop)
    (X : ι → ι → α) (n d T : ℕ) : Prop where
  setup : Large M P n d
  labels : Fintype.card α = n ^ 2
  layout : Layout c X
  room : 1000 * (T+1) * (d+T+1) ≤ n

lemma Frame.space (h : Frame M c P X n d T) : T + 3 < n := by
  have he := Nat.le_mul_of_pos_right (1000 * (T+1)) (show 0 < d+T+1 by omega)
  have := h.room
  omega

lemma Frame.allowance (h : Frame M c P X n d T) :
    8 * ((T+1) * spanCost n d T) * 2 ≤ n ^ 2 := by
  have he : 16 * (T + 1) * (T + 6 * d) ≤ n := by
    have hc := Nat.mul_le_mul_left (T+1)
      (show 16 * (T + 6*d) ≤ 1000 * (d+T+1) by omega)
    nlinarith only [hc, h.room]
  unfold spanCost
  nlinarith only [Nat.mul_le_mul_right n he]

/-- All structural invariants are stated relative to the original layout X. -/
structure Watch (M : Matroid α) (c : α → ι) (P : ι → ι → Prop)
    (X : ι → ι → α) (n d T t : ℕ) (j : ι) where
  frame : Frame M c P X n d T
  time : t ≤ T
  Y : ι → ι → α
  layout : Layout c Y
  fixed : fixes X P Y
  defect : ¬ M.IsBase (col Y j)
  U : Set ι
  used : U.ncard + budget T t ≤ 2 ^ (T+3)
  here : j ∈ U
  untouched : agreeOff X Y U
  E : Set ι
  excluded : E ⊆ U
  excludeBound : E.ncard ≤ t
  allowed : j ∉ E
  localMax : Blocked M c P Y E (budget T t)
  K : Set α
  loss : (Set.univ \ K).ncard ≤ t * spanCost n d T
  trace : ∀ i, ¬ active M Y j i →
    ¬ active M X j i ∧ face M Y j i ∩ K ⊆ face M X j i

namespace Watch

variable (s : Watch M c P X n d T t j)

def H : Set α := M.closure (col s.Y j)

lemma closed : Closed M s.H := M.closure_closure _

lemma rank_lt : rk M s.H < n := by
  rw [H, rk_closure]
  exact s.frame.setup.rank_lt s.layout s.defect

lemma in_span (i : ι) : s.Y i j ∈ s.H := s.frame.setup.in_span _ _ _

lemma dense : (Set.univ \ s.H).ncard ≤ spanCost n d T := by
  have hs : s.E.ncard + 3 < n :=
    (Nat.add_le_add_right (s.excludeBound.trans s.time) _).trans_lt s.frame.space
  have he := s.localMax.span s.frame.setup s.layout (budget_min _ _) hs s.allowed s.defect
  exact he.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (s.excludeBound.trans s.time) _))

lemma substantial {S : Set α} (h : s.H ∩ s.K ⊆ S) : ¬ Sparse n S := by
  have hsub : Set.univ \ S ⊆ (Set.univ \ s.H) ∪ (Set.univ \ s.K) := by
    rintro x ⟨hx, hn⟩
    by_cases hh : x ∈ s.H
    · exact Or.inr ⟨hx, fun hk ↦ hn (h ⟨hh,hk⟩)⟩
    exact Or.inl ⟨hx,hh⟩
  have hb : (Set.univ \ S).ncard ≤ (T + 1) * spanCost n d T := by
    rw [Nat.add_mul, one_mul, Nat.add_comm]
    exact (Set.ncard_le_ncard hsub).trans
      (union_bound s.dense (s.loss.trans (Nat.mul_le_mul_right _ s.time)))
  have hc := Set.ncard_diff_add_ncard_of_subset (Set.subset_univ S)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, s.frame.labels] at hc
  have := s.frame.allowance
  unfold Sparse
  omega

lemma fresh_ne (hk : k ∉ s.U) : k ≠ j := fun he ↦ hk (he.symm ▸ s.here)

lemma fresh_eq (hk : k ∉ s.U) : col s.Y k = col X k := by
  unfold col
  simp only [s.untouched k hk]

lemma fresh_face (hk : k ∉ s.U) (i : ι) : face M s.Y k i = face M X k i := by
  rw [face, rest, s.fresh_eq hk, s.untouched k hk i]
  rfl

lemma fresh_active (hk : k ∉ s.U) (i : ι) : active M s.Y k i ↔ active M X k i := by
  unfold active
  rw [s.fresh_face hk, s.untouched k hk i]

def start (h : Frame M c P X n d T) (hb : Best M c A P X)
    (hj : ¬ M.IsBase (col X j)) : Watch M c P X n d T 0 j where
  frame := h
  time := Nat.zero_le _
  Y := X
  layout := h.layout
  fixed := fun _ _ _ ↦ rfl
  defect := hj
  U := {j}
  used := by rw [Set.ncard_singleton]; exact budget_init _
  here := rfl
  untouched := fun _ _ _ ↦ rfl
  E := ∅
  excluded := Set.empty_subset _
  excludeBound := by simp
  allowed := Set.notMem_empty _
  localMax := fun Y _ hy _ ↦ hb.max Y hy.layout (fixes_chain hb.fixed hy.fixed)
  K := Set.univ
  loss := by simp
  trace := fun _ hi ↦ ⟨hi, Set.inter_subset_left⟩

end Watch
end Rota.Girth.Pivot
