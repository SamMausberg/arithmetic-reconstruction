import Arithmetic.Bases.Binary.RotaBinary

/-!
# Rado's theorem for finite integer polymatroids

At each step take a representative outside the span of the largest tight
subfamily of the other positions. Pinning it preserves the inequalities.
For ranks bounded by cardinality, the selected representatives are distinct.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary.Rank

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α] {I : Finset ι}
variable {R : Rank α} {f : ι → Finset α} {i : ι}

theorem Indep.greatest_tight {P : Rank ι} (hi : P.Indep I) :
    ∃ A ⊆ I, P.Tight A ∧ ∀ B ⊆ I, P.Tight B → B ⊆ A := by
  let L := I.powerset.filter P.Tight
  have hmem : ∀ A, A ∈ L ↔ A ⊆ I ∧ P.Tight A := by simp [L]
  obtain ⟨A, hA, hm⟩ := exists_max_image L Finset.card
    ⟨∅, (hmem _).mpr ⟨empty_subset _, tight_empty _⟩⟩
  obtain ⟨ha, ht⟩ := (hmem _).mp hA
  refine ⟨A, ha, ht, fun B hb ht' ↦ ?_⟩
  have hu := union_subset ha hb
  have he := eq_of_subset_of_card_le (show A ⊆ A ∪ B from subset_union_left)
    (hm _ ((hmem _).mpr ⟨hu, ht.union ht' (hi.subset hu)⟩))
  exact subset_union_right.trans (le_of_eq he.symm)

theorem Indep.choose_pin (hi : (R.expand f).Indep I) (h : i ∈ I) :
    ∃ x ∈ f i, ∃ hx : 0 < R {x}, ((R.pin x hx).expand f).Indep (I.erase i) := by
  obtain ⟨A, ha, ht, hm⟩ := (hi.subset (erase_subset i I)).greatest_tight
  have hsub := ha.trans (erase_subset _ _)
  have hn : i ∉ A := fun h ↦ notMem_erase _ _ (ha h)
  have hn' : ¬ R.Spans (A.biUnion f) (f i) := by
    intro hs
    have hle := hi _ (insert_subset h hsub)
    rw [card_insert_of_notMem hn, expand_apply, biUnion_insert, union_comm, hs.eq] at hle
    have he := ht.eq
    rw [expand_apply] at he
    omega
  have hex : ∃ x ∈ f i, ¬ R.Spans (A.biUnion f) {x} := by
    by_contra! hh
    exact hn' (Spans.of_forall hh)
  obtain ⟨x, hx, hns⟩ := hex
  have hp : 0 < R {x} := by
    have hle := R.subadd (A.biUnion f) {x}
    have hup := R.mono (show A.biUnion f ⊆ A.biUnion f ∪ {x} from subset_union_left)
    unfold Spans at hns
    omega
  refine ⟨x, hx, hp, fun B hb ↦ ?_⟩
  have hle := hi _ (hb.trans (erase_subset _ _))
  rw [expand_apply] at hle ⊢
  by_cases he : R (B.biUnion f) = B.card
  · have hs := biUnion_subset_biUnion_of_subset_left f (hm _ hb he)
    have hnot := (pin_drop_iff hp (B.biUnion f)).not.mpr (fun h ↦ hns (h.mono hs))
    omega
  have := le_pin_add_one hp (B.biUnion f)
  omega

/-- Rado's inequalities give representatives satisfying every rank inequality. -/
theorem Indep.represent [Nonempty α] (hi : (R.expand f).Indep I) :
    ∃ g : ι → α, (∀ i ∈ I, g i ∈ f i) ∧ ∀ J ⊆ I, J.card ≤ R (J.image g) := by
  induction I using Finset.strongInductionOn generalizing R
  case _ I ih =>
    obtain rfl | ⟨i, hiI⟩ := I.eq_empty_or_nonempty
    · exact ⟨fun _ ↦ Classical.arbitrary _, by simp⟩
    obtain ⟨x, hx, hp, ht⟩ := hi.choose_pin hiI
    obtain ⟨g, hg, hr⟩ := ih _ (erase_ssubset hiI) ht
    let u := fun j ↦ if j = i then x else g j
    have hu : ∀ J ⊆ I.erase i, J.image u = J.image g := by
      intro J hJ
      exact image_congr fun j hj ↦ if_neg (mem_erase.mp (hJ hj)).1
    refine ⟨u, fun j hj ↦ ?_, fun J hJ ↦ ?_⟩
    · by_cases he : j = i
      · subst j
        simpa [u] using hx
      simpa [u, he] using hg j (mem_erase.mpr ⟨he, hj⟩)
    by_cases h : i ∈ J
    · have hsub := erase_subset_erase i hJ
      have he : J.image u = insert x ((J.erase i).image g) := by
        rw [← hu _ hsub, show x = u i from (if_pos rfl).symm, ← image_insert, insert_erase h]
      have hle := hr _ hsub
      rw [he]
      rw [pin_apply] at hle
      have := R.mono (singleton_subset_iff.mpr (mem_insert_self x ((J.erase i).image g)))
      have := card_erase_add_one h
      omega
    have hsub : J ⊆ I.erase i := fun j hj ↦ mem_erase.mpr ⟨fun he ↦ h (he ▸ hj), hJ hj⟩
    rw [hu _ hsub]
    exact (hr J hsub).trans (pin_le hp _)

/-- Applying Rado's theorem to sets of possible representatives. -/
theorem rado_iff [Nonempty α] :
    (R.expand f).Indep I ↔
      ∃ g : ι → α, (∀ i ∈ I, g i ∈ f i) ∧ ∀ J ⊆ I, J.card ≤ R (J.image g) := by
  refine ⟨fun hi ↦ hi.represent, ?_⟩
  rintro ⟨g, hg, hr⟩ J hJ
  rw [expand_apply]
  refine (hr J hJ).trans (R.mono ?_)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  exact mem_biUnion.mpr ⟨i, hi, hg i (hJ hi)⟩

/-- Under the singleton cap, representatives can be required to be distinct. -/
theorem Indep.distinct [Nonempty α] (hi : (R.expand f).Indep I)
    (cap : ∀ A, R A ≤ A.card) :
    ∃ g : ι → α, (∀ i ∈ I, g i ∈ f i) ∧ Set.InjOn g I ∧ R (I.image g) = I.card := by
  obtain ⟨g, hg, hr⟩ := hi.represent
  have hle := hr _ Subset.rfl
  have hu := cap (I.image g)
  have hc : (I.image g).card = I.card := le_antisymm card_image_le (hle.trans hu)
  exact ⟨g, hg, card_image_iff.mp hc, by omega⟩

/-- The free rank, for which Rado's theorem specializes to Hall's theorem. -/
def free (α : Type*) [DecidableEq α] : Rank α where
  val := Finset.card
  empty := card_empty
  mono := fun h ↦ card_le_card h
  sub A B := by rw [Nat.add_comm]; exact (card_union_add_card_inter A B).le

@[simp] theorem free_apply (A : Finset α) : free α A = A.card := rfl

end Rota.Binary.Rank

namespace Rota.Binary

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α] {I : Finset ι}
variable {R : Rank α} {f : Side ι → Finset α} {w : Word ι}

theorem feas_expand_iff :
    Feas (R.expand f) I w ↔ (R.expand (fun i ↦ f (i,w i))).Indep I := by
  simp only [feas_iff, Rank.Indep, Rank.expand_apply, sel, image_biUnion]

theorem Feas.distinct [Nonempty α] (hw : Feas (R.expand f) I w)
    (cap : ∀ A, R A ≤ A.card) :
    ∃ g : ι → α, (∀ i ∈ I, g i ∈ f (i,w i)) ∧ Set.InjOn g I ∧ R (I.image g) = I.card :=
  (feas_expand_iff.mp hw).distinct cap

end Rota.Binary
