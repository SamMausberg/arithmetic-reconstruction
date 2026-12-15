import Arithmetic.Bases.Prefix.DeltaPackets

/-! Spanning along the flag and complements from the higher labels. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} [Finite α] {h m δ : ℕ} {R : Rank α} {F : ℕ → Set α}
  {O : ZMod m → Set α} {A B : Set α}

namespace Frame
variable (fr : Frame R F h δ)

omit [Finite α] in
include fr in
lemma level_eq {p : Fin (h+1)} {Q : Set α}
    (hr : R.over (F p.val) Q = 2) :
    R (F p.val ∪ Q) = R (F (p.val+1)) := by
  have ha := R.over_add (F p.val) Q
  rw [fr.rank _ (show p.val ≤ h+1 by omega),hr] at ha
  rw [fr.rank _ (show p.val+1 ≤ h+1 by omega)]
  omega

include fr in
/-- Having a basis of each of the first j successive minors implies
    spanning the flat of rank 2j. -/
lemma covers_prefix {j : ℕ} (hj : j ≤ h+1)
    (hl : ∀ p : Fin (h+1), p.val < j →
      ∃ Q ⊆ A, Q ⊆ F (p.val+1) ∧ R.over (F p.val) Q = 2) :
    F j ⊆ R.cl A := by
  induction j with
  | zero =>
    have hh : F 0 ⊆ R.cl ∅ := by
      rw [R.cl_sub_iff,empty_union,fr.rank _ (by omega),R.empty,mul_zero]
    exact hh.trans (R.cl_mono (empty_subset _))
  | succ j ih =>
    have hprev := ih (by omega) (fun p hp ↦ hl p (by omega))
    obtain ⟨Q,hq,hf,hr⟩ := hl ⟨j,hj⟩ (Nat.lt_succ_self _)
    have hs : F j ∪ Q ⊆ F (j+1) := union_subset (fr.step (Nat.le_succ _)) hf
    have he := R.cl_eq hs (fr.level_eq (p := ⟨j,hj⟩) hr)
    have hu : F j ∪ Q ⊆ R.cl A := union_subset hprev (hq.trans (R.subset_cl _))
    exact (R.subset_cl _).trans (he ▸ ((R.cl_mono hu).trans (R.cl_closed _).subset))

omit [Finite α] in
lemma spans_of_prefix {j : ℕ} (hl : R (A ∪ F j) = R A)
    (hs : B ⊆ A) (hb : R (F j ∪ B) = R univ) : R A = R univ := by
  have hh := R.mono (show F j ∪ B ⊆ A ∪ F j from
    union_subset subset_union_right (hs.trans subset_union_left))
  exact (R.max A).antisymm (by omega)

end Frame

namespace Packets
variable (P : Packets R F h δ O)

/-- The optional singleton of a centre. -/
def single (c : ZMod m) : Set α := range (fun a : Fin δ ↦ P.top a (offset c h))

/-- The positions strictly higher than an omission at j. -/
def higher (c : ZMod m) (j : ℕ) : Set α :=
  {x | ∃ s : Fin h, j ≤ s.val ∧ x ∈ P.onEdge s.succ (offset c s.val)} ∪ P.single c

omit [Finite α] in
lemma single_card (c : ZMod m) : (P.single c).ncard ≤ δ := by
  unfold single
  rw [← Nat.card_coe_set_eq]
  exact (Finite.card_range_le _).trans (Nat.card_fin δ).le

omit [Finite α] in
lemma higher_end (c : ZMod m) : P.higher c h = P.single c := by
  ext x
  simp [higher]

omit [Finite α] in
lemma higher_step (c : ZMod m) {j : ℕ} (hj : j < h) :
    P.higher c j = P.onEdge (Fin.succ ⟨j,hj⟩) (offset c j) ∪ P.higher c (j+1) := by
  ext x
  constructor
  · rintro (⟨s,hs,hx⟩ | hx)
    · rcases hs.eq_or_lt with hh | hh
      · have he : s = ⟨j,hj⟩ := Fin.ext hh.symm
        subst s
        exact Or.inl hx
      · exact Or.inr (Or.inl ⟨s,hh,hx⟩)
    · exact Or.inr (Or.inr hx)
  · rintro (hx | (⟨s,hs,hx⟩ | hx))
    · exact Or.inl ⟨⟨j,hj⟩,Nat.le_refl _,hx⟩
    · exact Or.inl ⟨s,by omega,hx⟩
    · exact Or.inr hx

lemma single_spans (c : ZMod m) :
    R (F (h+1) ∪ P.single c) = R univ := by
  have h₁ := P.frame.rank (h+1) le_rfl
  have h₂ := P.frame.total
  have h₃ := R.max (F (h+1) ∪ P.single c)
  have hd := P.frame.delta
  rcases (show δ = 0 ∨ δ = 1 by omega) with he | he
  · have h₄ := R.mono (show F (h+1) ⊆ F (h+1) ∪ P.single c from subset_union_left)
    omega
  · let a : Fin δ := ⟨0,by omega⟩
    have h₄ := P.frame.last_live (P.rows _) (P.extra a (offset c h))
    have h₅ := (R.over (F (h+1))).mono (show {P.top a (offset c h)} ⊆ P.single c from
      singleton_subset_iff.mpr ⟨a,rfl⟩)
    have h₆ := R.over_add (F (h+1)) (P.single c)
    omega

omit [Finite α] in
lemma add_level (p : Fin (h+1)) (e : ZMod m) (B : Set α) :
    R (F p.val ∪ (P.onEdge p e ∪ B)) = R (F (p.val+1) ∪ B) := by
  have hs := P.edge_subset p e
  have hh := P.frame.level_eq (p := p) (P.edge_rank p e)
  rw [← union_assoc]
  exact R.extend_eq (union_subset (P.frame.step (Nat.le_succ _)) hs) hh B

lemma higher_bound (c : ZMod m) {j : ℕ} (hj : j ≤ h) :
    R (F (j+1) ∪ P.higher c j) = R univ ∧
      (P.higher c j).ncard ≤ 2*(h-j)+δ := by
  by_cases he : j = h
  · subst j
    rw [P.higher_end]
    exact ⟨P.single_spans _,by simpa using P.single_card c⟩
  have hl : j < h := by omega
  obtain ⟨h₁,h₂⟩ := higher_bound c (show j+1 ≤ h from hl)
  rw [P.higher_step c hl]
  constructor
  · exact (P.add_level (Fin.succ ⟨j,hl⟩) (offset c j) _).trans h₁
  · apply le_trans (ncard_union_le _ _)
    rw [P.edge_card]
    omega
termination_by h-j
decreasing_by omega

/-- The hypothesis needed by the successive two-column selection theorem. -/
lemma candidates : R.Candidates F h P.higher := by
  intro c j hj
  obtain ⟨hs,hc⟩ := P.higher_bound c hj.le
  have hr := P.frame.level_rank (s := j) (by omega)
  have hl := P.frame.step_rank (s := j) hj.le
  have hu : R.over (F j) (P.higher c j ∪ F (j+1)) = R.over (F j) univ := by
    have ha := R.over_add (F j) (P.higher c j ∪ F (j+1))
    rw [union_comm (P.higher c j),← union_assoc,
      union_eq_self_of_subset_left (P.frame.step (Nat.le_succ _)),hs] at ha
    have hb := R.over_univ (F j)
    rw [union_comm]
    omega
  have h₁ := (R.over (F j)).cap (P.higher c j)
  have h₂ := (R.over (F j)).union_le (P.higher c j) (F (j+1))
  exact ⟨hl,by omega,hu⟩

/-- The final triple of ordinary labels in odd rank. -/
def topSet (z : ZMod m) : Set α :=
  P.onEdge (Fin.last h) (offset z (h-1)) ∪ P.single z

lemma top_base (z : ZMod m) : (R.over (F h)).Base (P.topSet z) := by
  have hh : R (F h ∪ P.topSet z) = R univ :=
    (P.add_level (Fin.last h) (offset z (h-1)) _).trans (P.single_spans z)
  have ha := R.over_add (F h) (P.topSet z)
  have hb := R.over_univ (F h)
  have hc := P.frame.level_rank (s := h) (by omega)
  apply (R.over (F h)).base_of_span (by omega)
  unfold topSet
  apply le_trans (ncard_union_le _ _)
  rw [P.edge_card]
  have hd := P.single_card z
  omega

end Packets
end Rota.Delta
