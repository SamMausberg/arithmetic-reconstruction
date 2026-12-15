import Arithmetic.Bases.RepeatedPoints.RotaFullFramePlace

/-!
# Repair invariants

A protected occurrence either has a prescribed slot or belongs to a
non-buffer row and has high frequency. No two protected occurrences in a
column coincide. The number of distinct points missing from a column,
added to its auxiliary uses, controls both the total work and the local
palette loads.
-/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Freeze.Board
open Balance

variable {β ι : Type*} [Fintype β] [Fintype ι] (D : Board β ι)

def protectedRows (X : D.Layout) (c : Fin D.b) : Set ι :=
  {i | X i c ∈ D.Q i ∨ (i ∉ D.J ∧ D.h < freq D.T (X i c))}

def deficit (X : D.Layout) (c : Fin D.b) := D.n - (strip X c).ncard

def hits (X : D.Layout) (i : ι) (c : Fin D.b) := (D.L i ∩ strip X c).ncard

structure Repair (g : ι → β → Fin D.b) (X : D.Layout) (u : Fin D.b → ℕ) : Prop
    extends D.Writes g X where
  clean : ∀ c, InjOn (col X c) (D.protectedRows X c)
  cap : ∀ c, u c ≤ D.h
  total : ∑ c, (D.deficit X c + u c) ≤ 2 * D.b * D.r
  load : ∀ i c, D.hits X i c + D.deficit X c ≤ 2 * (D.t i / 1000) + 6 * D.h + u c

variable {D} {g : ι → β → Fin D.b} {X Y : D.Layout} {c : Fin D.b}

lemma strip_bound (X : D.Layout) (c : Fin D.b) : (strip X c).ncard ≤ D.n := by
  rw [strip,← image_univ]
  exact (ncard_image_le (Set.toFinite _)).trans_eq ((ncard_univ _).trans
    ((Nat.card_eq_fintype_card).trans D.ok.rows))

lemma Painted.deficit (hy : D.Painted Y)
    (he : EqOn (col X c) (col Y c) (D.slots X c ∪ D.slots Y c)ᶜ) :
    D.deficit X c ≤ (D.slots X c ∪ D.slots Y c).ncard := by
  let U := D.slots X c ∪ D.slots Y c
  have hi : InjOn (col X c) Uᶜ := by
    intro i h k h' hh
    exact hy.clean c (x₁ := i) (x₂ := k) (fun hn ↦ h (Or.inr hn))
      (fun hn ↦ h' (Or.inr hn)) ((he h).symm.trans (hh.trans (he h')))
  have h₁ : Uᶜ.ncard ≤ (strip X c).ncard := by
    rw [← ncard_image_of_injOn hi]
    exact ncard_le_ncard (image_subset_range _ _)
  have h₂ := ncard_add_ncard_compl U
  rw [Nat.card_eq_fintype_card,D.ok.rows] at h₂
  change D.n - (strip X c).ncard ≤ U.ncard
  omega

lemma Painted.hits (hy : D.Painted Y)
    (he : EqOn (col X c) (col Y c) (D.slots X c ∪ D.slots Y c)ᶜ) (i : ι) :
    D.hits X i c ≤ 2 * (D.t i / 1000) + (D.slots X c ∪ D.slots Y c).ncard := by
  let U := D.slots X c ∪ D.slots Y c
  have hs : D.L i ∩ strip X c ⊆ (D.L i ∩ D.plain Y c) ∪ (col X c '' U) := by
    rintro _ ⟨hx,k,rfl⟩
    by_cases hk : k ∈ U
    · exact Or.inr ⟨k,hk,rfl⟩
    exact Or.inl ⟨hx,k,fun hn ↦ hk (Or.inr hn),(he hk).symm⟩
  exact (ncard_le_ncard hs).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add (hy.load _ _) (ncard_image_le (Set.toFinite _))))

lemma Plan.protected_inj (hg : D.Plan g) (hy : D.Painted Y) (hw : D.Writes g X)
    (he : EqOn (col X c) (col Y c) (D.slots X c ∪ D.slots Y c)ᶜ) :
    InjOn (col X c) (D.protectedRows X c) := by
  have hout {i} (hi : i ∉ D.J) : i ∉ D.slots X c ∪ D.slots Y c :=
    fun h ↦ hi (h.elim (fun hx ↦ slots_sub X c hx) (fun hy ↦ slots_sub Y c hy))
  intro i hi k hk h
  rcases hi with hi|hi <;> rcases hk with hk|hk
  · exact hg.injective hw c hi hk h
  · change X i c = X k c at h
    exact (hk.2.not_ge (shared_private (h ▸ hi) hk.1 (cell hw.rows _ _))).elim
  · change X i c = X k c at h
    exact (hi.2.not_ge (shared_private (h.symm ▸ hk) hi.1 (cell hw.rows _ _))).elim
  exact hy.clean c (x₁ := i) (x₂ := k)
    (fun hn ↦ hi.1 (slots_sub Y c hn)) (fun hn ↦ hk.1 (slots_sub Y c hn))
    ((he (hout hi.1)).symm.trans (h.trans (he (hout hk.1))))

lemma Plan.initial (hg : D.Plan g) : ∃ X u, D.Repair g X u := by
  obtain ⟨Y,hy⟩ := D.paint
  obtain ⟨X,hw,he⟩ := hg.place hy
  refine ⟨X,fun _ ↦ 0,hw,fun c ↦ hg.protected_inj hy hw (he c),fun _ ↦ Nat.zero_le _,?_,?_⟩
  · calc
      _ ≤ ∑ c, ((D.slots X c).ncard + (D.slots Y c).ncard) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [add_zero]
        exact (hy.deficit (he c)).trans (ncard_union_le _ _)
      _ ≤ D.b*D.r + D.b*D.r := by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add (slots_sum hw.rows) (slots_sum hy.rows)
      _ = _ := by ring
  intro i c
  have h₁ := hy.hits (he c) i
  have h₂ := hy.deficit (he c)
  have h₃ := (ncard_union_le _ _).trans (Nat.add_le_add (hg.slot_bound hw c) (hy.few c))
  have h₄ : 4 * D.r ≤ D.h := D.scale.buffer
  omega

end Rota.Full.Freeze.Board
