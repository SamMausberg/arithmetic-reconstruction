import Arithmetic.Bases.RepeatedPoints.RotaFullScale

/-! Data for constructing the rectangular block assignments. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

/-- The preliminary deterministic and geometric data. -/
structure Config (M : Matroid β) (B : ι → Set β) (n d L h k m : ℕ) where
  par : Params n d L h k m
  input : Inputs B n
  ground : M.E = univ
  rank : M.eRank = n
  high : HighGirth M n d
  basis : ∀ i, M.IsBase (B i)
  size : Block L h → ℕ
  buffer : ι → Block L h
  active : Fin L → Set ι
  old : β → Fin L × Bool
  groups : Groups B n L h k m size buffer active old
  A : Fin L → Set ι
  F : Fin L → Set β
  W : Set β
  D : ι → Set β
  gap : β → Fin L × Bool
  flats : Flats M B n d L h k m buffer active old A F W D gap

namespace Config

variable (X : Config M B n d L h k m)

/-- The positions reserved for a row in its active region. -/
def free (i : ι) : Set (Block L h) := {s | i ∈ X.A s.1.1}

/-- The remaining blocks of a row. -/
def passive (i : ι) : Set (Block L h) := (insert (X.buffer i) (X.free i))ᶜ

/-- Mandatory buffer labels. -/
def fixed (i : ι) : Set β := X.D i ∪ (B i ∩ X.W)

/-- Labels to distribute after removing the mandatory buffer labels. -/
def base (i : ι) : Set β := B i \ X.fixed i

/-- Eligible active pool for the row, empty for passive-only rows. -/
def eligible (i : ι) : Set β := ⋃ r, pool B n L X.A X.F X.W X.D r i

/-- Load assigned on the free blocks. -/
def demand (i : ι) : ℕ := ∑ s ∈ (X.free i).toFinset, X.size s

/-- An active offer for a physical point comes from outside both special sets. -/
def smallPoint (p : β) : Prop := p ∉ ultra B n L ∧ p ∉ X.W

/-- A weight vector compared at two passive blocks on a fixed row subset. -/
def steady (w : ι → β → Block L h → ℝ) (i : ι) (Y : Set β) (e : ℝ) : Prop :=
  ∀ s ∈ X.passive i, ∀ t ∈ X.passive i,
    |∑ p ∈ Y.toFinset, (w i p s - w i p t)| ≤ e

lemma fixed_sub (i : ι) : X.fixed i ⊆ B i :=
  union_subset (X.flats.source i) inter_subset_left

lemma free_iff (i : ι) (s : Block L h) : s ∈ X.free i ↔ i ∈ X.A s.1.1 := Iff.rfl

lemma passive_iff (i : ι) (s : Block L h) :
    s ∈ X.passive i ↔ s ≠ X.buffer i ∧ i ∉ X.A s.1.1 := by
  simp [passive,free]

lemma active_unique {i : ι} {r t : Fin L} (hr : i ∈ X.A r) (ht : i ∈ X.A t) : r = t := by
  by_contra h
  exact Set.disjoint_left.mp (X.groups.disjoint r t h) (X.flats.retained r hr)
    (X.flats.retained t ht)

lemma disjoint {i : ι} {r : Fin L} (hr : i ∈ X.A r) : (X.buffer i).1.1 ≠ r :=
  X.groups.distinct r i (X.flats.retained r hr)

lemma buffer_not_free (i : ι) : X.buffer i ∉ X.free i := fun h ↦ X.disjoint h rfl

lemma eligible_eq {i : ι} {r : Fin L} (hi : i ∈ X.A r) :
    X.eligible i = (B i ∩ X.F r) \ (ultra B n L ∪ X.W ∪ X.D i) := by
  have he (t : Fin L) (ht : i ∈ X.A t) : t = r := X.active_unique ht hi
  ext p
  simp only [eligible, mem_iUnion, pool]
  constructor
  · rintro ⟨t,h⟩
    split at h
    · rename_i ht
      rwa [← he t ht]
    exact False.elim h
  · exact fun hp ↦ ⟨r, by rwa [if_pos hi]⟩

lemma eligible_info {i : ι} {p : β} (hp : p ∈ X.eligible i) :
    p ∈ X.base i ∧ X.smallPoint p ∧ ∃ r, i ∈ X.A r ∧ p ∈ X.F r := by
  obtain ⟨r,h⟩ := mem_iUnion.mp hp
  unfold pool at h
  split at h
  · rename_i hr
    exact ⟨⟨h.1.1, fun h' ↦ h.2 (h'.elim Or.inr (fun h'' ↦ Or.inl (Or.inr h''.2)))⟩,
      ⟨fun h' ↦ h.2 (.inl (.inl h')), fun h' ↦ h.2 (.inl (.inr h'))⟩,r,hr,h.1.2⟩
  exact False.elim h

lemma eligible_sub (i : ι) : X.eligible i ⊆ X.base i := fun _ h ↦ (X.eligible_info h).1

lemma pools (r : Fin L) (i : ι) (hi : i ∈ X.A r) :
    pool B n L X.A X.F X.W X.D r i = X.eligible i := by
  rw [X.eligible_eq hi,pool,if_pos hi]

lemma base_sub (i : ι) : X.base i ⊆ B i := diff_subset

lemma unmarked {i : ι} {p : β} (hp : p ∈ X.base i) : p ∉ X.W :=
  fun h ↦ hp.2 (.inr ⟨hp.1,h⟩)

lemma size_real (s : Block L h) : |(X.size s:ℝ) - (n:ℝ)/k| ≤ 1 :=
  X.par.width_r (X.groups.width s)

lemma sum_free {i : ι} {r : Fin L} (hi : i ∈ X.A r)
    {α : Type*} [AddCommMonoid α] (f : Block L h → α) :
    ∑ s ∈ (X.free i).toFinset, f s = ∑ z : Slot h, f (blockAt r z) := by
  have h : (X.free i).toFinset = Finset.univ.filter (fun s : Block L h ↦ s.1.1 = r) := by
    ext s
    simp only [mem_toFinset,X.free_iff,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun hs ↦ X.active_unique hs hi,fun hs ↦ hs.symm ▸ hi⟩
  rw [h,Finset.sum_filter,sum_slots]
  simp [blockAt,Finset.sum_ite_irrel]

lemma card_free {i : ι} {r : Fin L} (hi : i ∈ X.A r) : (X.free i).ncard = 2*h := by
  simpa [Set.ncard_eq_toFinset_card'] using X.sum_free hi (fun _ ↦ (1:ℕ))

lemma no_free {i : ι} (hi : ¬ ∃ r, i ∈ X.A r) : X.free i = ∅ :=
  Set.eq_empty_of_forall_notMem (fun s hs ↦ hi ⟨s.1.1,hs⟩)

lemma bound_free (i : ι) : (X.free i).ncard ≤ 2*h := by
  by_cases hi : ∃ r, i ∈ X.A r
  · obtain ⟨r,hr⟩ := hi
    exact (X.card_free hr).le
  simp [X.no_free hi]

lemma card_passive (i : ι) : (X.passive i).ncard + ((X.free i).ncard+1) = k := by
  have h := Set.ncard_add_ncard_compl (insert (X.buffer i) (X.free i))
  rw [Set.ncard_insert_of_notMem (X.buffer_not_free i), Nat.card_eq_fintype_card,
    X.par.card_block, Nat.add_comm] at h
  exact h

lemma many_passive (i : ι) : k ≤ 2 * (X.passive i).ncard := by
  have h : 100 * h ≤ k := by
    rw [← X.par.blocks]
    exact Nat.mul_le_mul_right _ (by have := X.par.Llo; omega)
  have := X.bound_free i
  have := X.card_passive i
  have := X.par.kbig
  omega

end Config

end Rota.Full
