import Arithmetic.Bases.LabelledGirth.RotaGirthReachStep

/-!
# Marking rows in order of discovery

A new mark is witnessed by a valid state whose other changed positions
in the current column were marked earlier. The earliest time a row is
marked supplies its height. The two branches of an exchange suffice
to cover every fresh exterior entry by a mark one level later.
-/

noncomputable section
namespace Rota.Girth.Pivot.Frame

open Set Matroid
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {X : ι → ι → α} {P : ι → ι → Prop} {n d T t r : ℕ} {i j k : ι}
  (h : Frame M c P X n d T)

def seen (_h : Frame M c P X n d T) : ℕ → ι → Set ι :=
  Nat.rec (fun _ ↦ ∅) (fun u S j ↦ S j ∪
    {i | ∃ s : Watch M c P X n d T (u+1) j, s.marks i ∧
      ∀ l, l ≠ i → s.Y l j ≠ X l j → l ∈ S j})

lemma seen_succ : h.seen (t+1) j = h.seen t j ∪
    {i | ∃ s : Watch M c P X n d T (t+1) j, s.marks i ∧
      ∀ l, l ≠ i → s.Y l j ≠ X l j → l ∈ h.seen t j} := rfl

lemma seen_mono (ht : t ≤ r) : h.seen t j ⊆ h.seen r j := by
  induction r, ht using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ u _ ih =>
    rw [h.seen_succ]
    exact ih.trans Set.subset_union_left

lemma seen_bound (t : ℕ) (j : ι) : (h.seen t j).ncard ≤ 9 * d := by
  apply le_trans _ (h.setup.nonflex_count h.labels h.layout j)
  refine Set.ncard_le_ncard ?_
  induction t with
  | zero => exact Set.empty_subset _
  | succ t ih =>
    rw [h.seen_succ]
    rintro i (hi | ⟨s,hm,-⟩)
    · exact ih hi
    exact hm.2

def height (_t : ℕ) (j i : ι) : ℕ :=
  if hw : ∃ u, i ∈ h.seen u j then Nat.find hw else 0

lemma height_le (hi : i ∈ h.seen r j) : h.height t j i ≤ r := by
  have he : ∃ u, i ∈ h.seen u j := ⟨r,hi⟩
  rw [height, dif_pos he]
  exact Nat.find_min' he hi

lemma birth (hi : i ∈ h.seen t j) :
    ∃ r, r+1 ≤ t ∧ h.height t j i = r+1 ∧
      ∃ s : Watch M c P X n d T (r+1) j, s.marks i ∧
        ∀ l, l ≠ i → s.Y l j ≠ X l j → l ∈ h.seen r j := by
  have he : ∃ u, i ∈ h.seen u j := ⟨t,hi⟩
  have hw : i ∈ h.seen (h.height t j i) j := by
    rw [height, dif_pos he]
    exact Nat.find_spec he
  have ht : h.height t j i ≤ t := h.height_le hi
  cases hh : h.height t j i with
  | zero =>
    rw [hh] at hw
    exact False.elim (Set.notMem_empty _ hw)
  | succ r =>
    rw [hh, h.seen_succ] at hw
    refine ⟨r, by omega, rfl, hw.resolve_left ?_⟩
    intro hbad
    have hl : h.height t j i ≤ r := h.height_le hbad
    omega

lemma witness_cover (s : Watch M c P X n d T r j) (hrt : r ≤ t) (ht : t < T)
    (hs : ∀ i, s.Y i j ≠ X i j → i ∈ h.seen r j) :
    ReachCover X P (h.seen (t+1)) T j s.H := by
  refine ⟨s.U, le_trans (Nat.le_add_right _ _) s.used, ?_⟩
  intro i l ho hfl hfj
  by_cases hl : l ∈ s.U
  · exact Or.inl hl
  have hr' : r < T := hrt.trans_lt ht
  have hx : s.Y i l ∉ s.H := by rw [s.untouched l hl]; exact ho
  by_cases hi : s.Y i j = X i j
  · by_cases hc : s.canRestore i l
    · obtain ⟨u, hu, he⟩ := s.keep_owner hr' hl hfj hfl hx hc hi
      refine Or.inr (Or.inl (h.seen_mono (Nat.succ_le_succ hrt) ?_))
      rw [h.seen_succ]
      exact Or.inr ⟨u, hu, fun k hk hne ↦ hs k (fun hm ↦ hne ((he k hk).trans hm))⟩
    obtain ⟨u, hu, he⟩ := s.take_donor hr' hl hfj hfl hc
    refine Or.inr (Or.inr (h.seen_mono (Nat.succ_le_succ hrt) ?_))
    rw [h.seen_succ]
    exact Or.inr ⟨u, hu, fun k hk hne ↦ False.elim (hne (he k hk))⟩
  exact Or.inr (Or.inl (h.seen_mono (hrt.trans (Nat.le_succ _)) (hs i hi)))

lemma step (ht : t < T) (hi : i ∈ h.seen t j) :
    ∃ H : Set α, Closed M H ∧ X i j ∉ H ∧
      (∀ k, P k j → X k j ∈ H) ∧
      (∀ k, k ≠ i → X k j ∉ H → k ∈ h.seen t j ∧ h.height t j k < h.height t j i) ∧
      ReachCover X P (h.seen (t+1)) T j H := by
  obtain ⟨r,hr,he,s,hm,hs⟩ := h.birth hi
  refine ⟨s.H,s.closed,hm.1,?_,?_,h.witness_cover s hr ht ?_⟩
  · intro k hp
    rw [← s.fixed k j hp]
    exact s.in_span k
  · intro k hk ho
    have hx := hs k hk (fun hu ↦ ho (hu ▸ s.in_span k))
    have hle : h.height t j k ≤ r := h.height_le hx
    exact ⟨h.seen_mono (by omega : r ≤ t) hx, by omega⟩
  intro k hne
  by_cases hk : k = i
  · subst k
    have hx : i ∈ h.seen (h.height t j i) j := by
      have hu : ∃ u, i ∈ h.seen u j := ⟨t,hi⟩
      rw [height, dif_pos hu]
      exact Nat.find_spec hu
    rwa [he] at hx
  exact h.seen_mono (Nat.le_succ r) (hs k hk hne)

end Rota.Girth.Pivot.Frame
