import Arithmetic.Bases.LabelledGirth.RotaGirthReachBranch

/-!
# Continuing the exploration

A failed restoration starts a new state at the untouched donor.
A successful restoration changes just one entry of the column being
explored. In each case the original label at the changed position lies
outside the new span, and its original coordinate hyperplane is large.
-/

noncomputable section
namespace Rota.Girth.Pivot.Watch

open Set Matroid

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {X : ι → ι → α} {P : ι → ι → Prop} {n d T t : ℕ} {i j k : ι}
  (s : Watch M c P X n d T t j)

def marks (i : ι) : Prop := X i j ∉ s.H ∧ ¬ flex M X n j i

lemma take_donor (ht : t < T) (hk : k ∉ s.U) (hfj : ¬ P i j) (hfk : ¬ P i k)
    (hc : ¬ s.canRestore i k) :
    ∃ u : Watch M c P X n d T (t+1) k, u.marks i ∧ Apart X u.Y k i := by
  obtain ⟨hi, hz, hmax⟩ := s.no_restore hc
  let B := turn s.Y i j k
  have hb : Layout c B := turn_layout s.layout _ _ _
  have he : k ∉ s.E := fun h ↦ hk (s.excluded h)
  have hm := Move.swap s.layout hfj hfk s.allowed he
  have hap : Apart s.Y B k i := fun _ hr ↦ turn_row hr
  have hmem : B i k ∈ face M s.Y k i := by unfold B; rw [turn_right]; exact hz
  have hspan := hap.span_eq s.layout hb hmem
  have hact : active M B k i := by
    unfold active face
    rw [hap.rest_eq s.layout hb]
    exact hmem
  let u : Watch M c P X n d T (t+1) k := {
    frame := s.frame
    time := ht
    Y := B
    layout := hb
    fixed := fixes_chain s.fixed hm.fixed
    defect := active_not_base hact
    U := insert k s.U
    used := by
      have := Set.ncard_insert_le k s.U
      have := s.used
      rw [budget_step ht] at this
      omega
    here := Or.inl rfl
    untouched := by
      intro l hl r
      have h₁ : l ≠ k := fun e ↦ hl (Or.inl e)
      have h₂ : l ∉ s.U := fun e ↦ hl (Or.inr e)
      have h₃ : l ≠ j := s.fresh_ne h₂
      exact (turn_other h₃ h₁).trans (s.untouched l h₂ r)
    E := insert j s.E
    excluded := by
      rintro l (rfl | hl)
      · exact Or.inr s.here
      exact Or.inr (s.excluded hl)
    excludeBound := (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right s.excludeBound _)
    allowed := fun h ↦ h.elim (s.fresh_ne hk) he
    localMax := hmax
    K := Set.univ
    loss := by simp
    trace := by
      intro r hr
      obtain ⟨h₁,h₂⟩ := hap.pull s.layout hb s.frame.setup.ground hi
        (K := Set.univ) (Or.inl hmem) hr
      rw [s.fresh_face hk] at h₂
      exact ⟨fun h ↦ h₁ ((s.fresh_active hk r).mpr h), h₂⟩ }
  have hspan' : u.H = face M X k i := hspan.trans (s.fresh_face hk i)
  have hni : ¬ active M X k i := fun h ↦ hi ((s.fresh_active hk i).mpr h)
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · rw [hspan']
    exact hni
  · exact fun h ↦ h.elim hni (u.substantial
      (Set.inter_subset_left.trans (le_of_eq hspan')))
  intro l hl
  exact (hap l hl).trans (s.untouched k hk l)

lemma keep_owner (ht : t < T) (hk : k ∉ s.U) (hfj : ¬ P i j) (hfk : ¬ P i k)
    (ho : s.Y i k ∉ s.H) (hc : s.canRestore i k) (hi : s.Y i j = X i j) :
    ∃ u : Watch M c P X n d T (t+1) j, u.marks i ∧ Apart s.Y u.Y j i := by
  obtain ⟨hr, Z, V, hm, hsz, hmax, hbad, hap, hz⟩ := s.restored ht hk hfj hfk ho hc
  have hnew : Z i j ∉ M.closure (col s.Y j) := by rw [hz]; exact ho
  let u : Watch M c P X n d T (t+1) j := {
    frame := s.frame
    time := ht
    Y := Z
    layout := hm.layout
    fixed := fixes_chain s.fixed hm.fixed
    defect := hbad
    U := s.U ∪ V
    used := by
      have := Set.ncard_union_le s.U V
      have := s.used
      omega
    here := Or.inl s.here
    untouched := by
      intro l hl r
      exact (hm.stay l (fun e ↦ hl (Or.inr e)) r).trans
        (s.untouched l (fun e ↦ hl (Or.inl e)) r)
    E := s.E
    excluded := s.excluded.trans Set.subset_union_left
    excludeBound := s.excludeBound.trans (Nat.le_succ _)
    allowed := s.allowed
    localMax := hmax
    K := s.K ∩ s.H
    loss := by
      have he : Set.univ \ (s.K ∩ s.H) ⊆ (Set.univ \ s.K) ∪ (Set.univ \ s.H) := by
        rintro x ⟨hx, hn⟩
        by_cases h : x ∈ s.K
        · exact Or.inr ⟨hx, fun hh ↦ hn ⟨h, hh⟩⟩
        exact Or.inl ⟨hx, h⟩
      rw [Nat.add_mul, one_mul]
      exact (Set.ncard_le_ncard he).trans (union_bound s.loss s.dense)
    trace := by
      intro r h
      obtain ⟨h₁,h₂⟩ := hap.pull s.layout hm.layout s.frame.setup.ground hr
        (K := s.H) (Or.inr ⟨hnew, Set.Subset.rfl⟩) h
      obtain ⟨h₃,h₄⟩ := s.trace r h₁
      exact ⟨h₃, fun _ hx ↦ h₄ ⟨h₂ ⟨hx.1, hx.2.2⟩, hx.2.1⟩⟩ }
  have hs : u.H ∩ s.H ⊆ face M s.Y j i :=
    hap.span_inter s.frame.setup.ground s.layout hm.layout hnew
  obtain ⟨hn, hi'⟩ := s.trace i hr
  refine ⟨u, ⟨?_, ?_⟩, hap⟩
  · rw [← hi]
    exact fun h ↦ hr (hs ⟨h, s.in_span i⟩)
  exact fun h ↦ h.elim hn (u.substantial (fun _ hx ↦ hi' ⟨hs ⟨hx.1, hx.2.2⟩, hx.2.1⟩))

end Rota.Girth.Pivot.Watch
