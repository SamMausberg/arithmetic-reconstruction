import Arithmetic.Bases.Prefix.DeltaSplice

/-! Inductively select disjoint complementary columns, with the last four
    positions handled by the rank-four lemma. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α β : Type*} {h δ s : ℕ}

/-- A flag in rank 2h+2+δ. Only the even-rank flats are recorded. -/
structure Frame (R : Rank α) (F : ℕ → Set α) (h δ : ℕ) : Prop where
  delta : δ ≤ 1
  total : R univ = 2 * (h+1) + δ
  step : Monotone F
  rank : ∀ j ≤ h+1, R (F j) = 2*j

namespace Frame
variable {R : Rank α} {F : ℕ → Set α}

lemma zero_over [Finite α] (f : Frame R F h δ) : R.over (F 0) = R := by
  have h₀ : F 0 ⊆ R.cl ∅ := by
    rw [R.cl_sub_iff,empty_union,R.empty,f.rank 0 (Nat.zero_le _),mul_zero]
  exact (R.over_eq_of_cl (empty_subset _) h₀).trans R.over_empty

lemma level_rank (f : Frame R F h δ) (hs : s ≤ h+1) :
    (R.over (F s)) univ = 2*(h+1-s)+δ := by
  have hr := R.over_univ (F s)
  rw [f.rank s hs,f.total] at hr
  omega

lemma step_rank (f : Frame R F h δ) (hs : s ≤ h) :
    R.over (F s) (F (s+1)) = 2 := by
  have hr := R.over_add (F s) (F (s+1))
  rw [union_eq_self_of_subset_left (f.step (Nat.le_succ _)),
    f.rank s (by omega), f.rank _ (by omega)] at hr
  omega

end Frame

namespace Rank

variable {R : Rank α} {X Y A B : Set α}

def Tail (R : Rank α) (δ : ℕ) (X Y : Set α) : Prop :=
  (δ = 0 → R.Paired X Y) ∧ (δ = 1 → R.Base X ∧ R.Base Y)

/-- Before the last step both rows are guaranteed bases. At the end the
    necessary conclusion depends on the parity of the rank. -/
def Ready (R : Rank α) (h δ s : ℕ) (X Y : Set α) : Prop :=
  (s < h → R.Base X ∧ R.Base Y) ∧ (s = h → R.Tail δ X Y)

lemma ready_of_bases [Finite α] (hr : R univ = 2*(h+1-s)+δ)
    (hx : R.Base X) (hy : R.Base Y) : R.Ready h δ s X Y := by
  refine ⟨fun _ ↦ ⟨hx,hy⟩, fun hs ↦ ⟨fun hδ ↦ ?_,fun _ ↦ ⟨hx,hy⟩⟩⟩
  exact R.paired_of_bases (by omega) hx hy

lemma Select.weaken {P Q : Set α → Set α → Prop} (p : R.Select X Y A B P)
    (h : ∀ X Y, P X Y → Q X Y) : R.Select X Y A B Q := by
  obtain ⟨x,hx,x',hx',y,hy,y',hy',hxx,hyy,ha,hb,hp⟩ := p
  exact ⟨x,hx,x',hx',y,hy,y',hy',hxx,hyy,ha,hb,h _ _ hp⟩

variable [Finite α] [Finite β] {F : ℕ → Set α} {C : Set β} {H : β → ℕ → Set α}

/-- The higher layers on every candidate column complement the omitted layer. -/
def Candidates (R : Rank α) (F : ℕ → Set α) (h : ℕ) (H : β → ℕ → Set α) : Prop :=
  ∀ c j, j < h → (R.over (F j)).Comp (F (j+1)) (H c j)

lemma next_pair (fr : Frame R F h δ) (hg : R.Candidates F h H)
    (hs : s < h) (hc : C.ncard = 2*(h-s)+δ)
    (hr : (R.over (F s)).Ready h δ s X Y) :
    ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ (R.over (F s)).Select X Y (H a s) (H b s)
      ((R.over (F (s+1))).Ready h δ (s+1)) := by
  obtain ⟨hx,hy⟩ := hr.1 hs
  have toReady : ∀ a b, (R.over (F s)).Preserve (F (s+1)) X Y (H a s) (H b s) →
      (R.over (F s)).Select X Y (H a s) (H b s) ((R.over (F (s+1))).Ready h δ (s+1)) := by
    intro a b hab
    apply Select.weaken hab
    intro P Q hp
    change ((R.over (F s)).over (F (s+1))).Base P ∧
      ((R.over (F s)).over (F (s+1))).Base Q at hp
    rw [R.over_nested (fr.step (Nat.le_succ _))] at hp
    exact ready_of_bases (fr.level_rank (by omega)) hp.1 hp.2
  by_cases h₃ : 2 < C.ncard
  · obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := (two_lt_ncard_iff).mp h₃
    rcases (R.over (F s)).three_complements hx hy
      (hg a s hs) (hg b s hs) (hg c s hs) with hg' | hg' | hg'
    · exact ⟨a,ha,b,hb,hab,toReady _ _ hg'⟩
    · exact ⟨a,ha,c,hc',hac,toReady _ _ hg'⟩
    · exact ⟨b,hb,c,hc',hbc,toReady _ _ hg'⟩
  obtain ⟨a,ha,b,hb,hab⟩ := (one_lt_ncard).mp (show 1 < C.ncard by omega)
  refine ⟨a,ha,b,hb,hab,?_⟩
  have hdim := fr.level_rank (s := s) (by omega)
  have hl := (R.over (F s)).four_complements (show (R.over (F s)) univ = 4 by omega)
    hx hy (hg a s hs) (hg b s hs)
  apply hl.weaken
  intro P Q hp
  rw [R.over_nested (fr.step (Nat.le_succ _))] at hp
  exact ⟨fun hl ↦ by omega,fun _ ↦ ⟨fun _ ↦ hp, fun he ↦ by omega⟩⟩

/-- A column has full rank after restoring the lower flat. -/
def CompleteAt (R : Rank α) (F : ℕ → Set α) (H : β → ℕ → Set α)
    (j : ℕ) (a : β) (x y : α) : Prop :=
  R ((F j ∪ H a j) ∪ {x,y}) = R univ

omit [Finite α] [Finite β] in
lemma completeAt_of_pair {a : β} {x y : α}
    (ht : (R.over (F s)).Comp (F (s+1)) (H a s))
    (hp : (R.over (F s)).over (H a s) {x,y} = 2) : R.CompleteAt F H s a x y := by
  rw [R.over_over] at hp
  have h₁ := ht.high
  have h₂ := R.over_univ (F s)
  have h₃ := R.over_add (F s) (H a s)
  have h₄ := R.over_add (F s ∪ H a s) {x,y}
  unfold CompleteAt
  omega

theorem choose_suffix [Nonempty α] [Nonempty β] {s : ℕ} {C : Set β} {X Y : Set α}
    (fr : Frame R F h δ) (hg : R.Candidates F h H)
    (hs : s ≤ h) (hc : C.ncard = 2*(h-s)+δ)
    (hr : (R.over (F s)).Ready h δ s X Y) :
    ∃ (c : Early h → β) (x y : Early h → α),
      Takes c (suffix h s) C ∧ Takes x (suffix h s) X ∧ Takes y (suffix h s) Y ∧
      (∀ i ∈ suffix h s, R.CompleteAt F H i.1.val (c i) (x i) (y i)) ∧
      (R.over (F h)).Tail δ (X \ (x '' suffix h s)) (Y \ (y '' suffix h s)) := by
  by_cases he : s = h
  · subst s
    let x : Early h → α := fun _ ↦ Classical.arbitrary α
    let c : Early h → β := fun _ ↦ Classical.arbitrary β
    rw [suffix_end]
    refine ⟨c,x,x,takes_empty _ _,takes_empty _ _,takes_empty _ _,?_,?_⟩
    · simp
    · simpa using hr.2 rfl
  have hl : s < h := by omega
  obtain ⟨a,ha,b,hb,hab,u,hu,v,hv,w,hw,z,hz,huv,hwz,huw,hvz,hnext⟩ :=
    next_pair fr hg hl hc hr
  have hc' : (C \ {a,b}).ncard = 2*(h-(s+1))+δ := by
    have hn := ncard_diff_add_ncard_of_subset (pair_subset_iff.mpr ⟨ha,hb⟩)
    rw [ncard_pair hab] at hn
    omega
  obtain ⟨c,x,y,hc₁,hx₁,hy₁,hh,ht⟩ := choose_suffix fr hg (Nat.succ_le_iff.mpr hl) hc' hnext
  refine ⟨splice s a b c, splice s u v x, splice s w z y,
    splice_takes hl ha hb hab hc₁, splice_takes hl hu hv huv hx₁, splice_takes hl hw hz hwz hy₁,
    ?_,?_⟩
  · intro i hi
    rcases at_step hl i hi with rfl | rfl | hl'
    · simpa only [splice_zero] using completeAt_of_pair (hg a s hl) huw
    · simpa only [splice_one] using completeAt_of_pair (hg b s hl) hvz
    · rw [splice_later hl',splice_later hl',splice_later hl']
      exact hh i hl'
  · rw [splice_unused hl,splice_unused hl]
    exact ht
termination_by h-s
decreasing_by omega

/-- The selection procedure, before lower labels are inserted. -/
theorem choose_centres [Nonempty α] [Nonempty β]
    (fr : Frame R F h δ) (hg : R.Candidates F h H)
    (hc : Nat.card β = 2*h+δ) (hX : R.Base X) (hY : R.Base Y) :
    ∃ (c : Early h → β) (x y : Early h → α),
      Injective c ∧ Injective x ∧ Injective y ∧
      (∀ i, x i ∈ X) ∧ (∀ i, y i ∈ Y) ∧
      (∀ i, R.CompleteAt F H i.1.val (c i) (x i) (y i)) ∧
      (R.over (F h)).Tail δ (X \ range x) (Y \ range y) := by
  have hr : (R.over (F 0)).Ready h δ 0 X Y := by
    rw [fr.zero_over]
    exact ready_of_bases (by simpa using fr.total) hX hY
  obtain ⟨c,x,y,hc',hx,hy,hh,ht⟩ := choose_suffix fr hg (Nat.zero_le _)
    (show (univ : Set β).ncard = 2*(h-0)+δ by simpa) hr
  rw [suffix_all,takes_univ] at hc' hx hy
  rw [suffix_all] at hh
  rw [suffix_all,image_univ,image_univ] at ht
  exact ⟨c,x,y,hc'.2,hx.2,hy.2,hx.1,hy.1,fun i ↦ hh i (mem_univ i),ht⟩

end Rank
end Rota.Delta
