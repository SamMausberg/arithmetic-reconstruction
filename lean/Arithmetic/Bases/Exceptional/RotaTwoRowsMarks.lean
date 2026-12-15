import Arithmetic.Bases.Binary.RotaBinaryRado

/-!
# Distributing two copies of a row

Each of the two rows sends two copies of every element to the slots. The
aggregate rank inequalities and the partition lemma give each slot two marks
forming an independent pair in its projection.
-/
open Finset Rota.Binary
open scoped Classical

noncomputable section
namespace Rota.TwoRows

variable {ι α : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]
variable {B C E : Finset α} {P R : Rank α} {Q : ι → Rank α}

/-- Each slot has rank at most two and has no loops in the two rows. -/
structure Projection (P : Rank α) (E : Finset α) : Prop where
  upper : ∀ A, P A ≤ 2
  single : ∀ x ∈ E, P {x} = 1

/-- The aggregate rank assumption on all subsets of the two rows. -/
def Aggregate (R : Rank α) (Q : ι → Rank α) (E : Finset α) : Prop :=
  ∀ A ⊆ E, 2 * R A ≤ ∑ i, Q i A

/-- Marks in a row, together with an assignment recording their slots. -/
structure Marks (Q : ι → Rank α) (B : Finset α) (f : Side α → ι) (a b : ι → Side α) : Prop where
  left : ∀ i, (a i).1 ∈ B ∧ f (a i) = i
  right : ∀ i, (b i).1 ∈ B ∧ f (b i) = i
  edge : ∀ i, 2 ≤ Q i {(a i).1, (b i).1}

/-- The two copies of each element appear as the two sides offered by it. -/
def doubled (P : Rank α) : Rank (Side α) := P.expand fun s ↦ {s.1}

theorem doubled_apply (P : Rank α) (A : Finset (Side α)) :
    doubled P A = P (A.image Prod.fst) := by rw [doubled, Rank.expand_apply, biUnion_singleton]

omit [DecidableEq ι] in
theorem Aggregate.capacity (ha : Aggregate R Q E) (hb : B ⊆ E) (hi : R.Indep B) :
    Rank.Capacity (fun i ↦ doubled (Q i)) (offered B) := by
  intro A hA
  have hsub : A.image Prod.fst ⊆ B := by
    intro x hx
    obtain ⟨⟨y,b⟩, hy, rfl⟩ := mem_image.mp hx
    exact mem_offered.mp (hA hy)
  have hs : A ⊆ offered (A.image Prod.fst) := by
    rintro ⟨x,b⟩ hx
    exact mem_offered.mpr (mem_image.mpr ⟨(x,b), hx, rfl⟩)
  have hc := card_le_card hs
  rw [card_offered] at hc
  simp only [doubled_apply]
  exact hc.trans ((Nat.mul_le_mul_left 2 (hi _ hsub)).trans (ha _ (hsub.trans hb)))

theorem Aggregate.marks [Nonempty ι] (ha : Aggregate R Q E)
    (hq : ∀ i, Projection (Q i) E) (hb : B ⊆ E) (hi : R.Indep B)
    (hc : B.card = Fintype.card ι) :
    ∃ f a b, Marks Q B f a b := by
  obtain ⟨f, hf⟩ := Rank.partition (ha.capacity hb hi)
  let A := fun i ↦ Rank.cell (offered B) f i
  have hle (i) : (A i).card ≤ Q i ((A i).image Prod.fst) := by
    rw [← doubled_apply]
    exact (hf i).le
  have hu : ∀ i ∈ univ, (A i).card ≤ 2 := fun i _ ↦ (hle i).trans ((hq i).upper _)
  have he : ∑ i, (A i).card = ∑ _i : ι, 2 := by
    unfold A Rank.cell
    rw [sum_card_fiberwise_eq_card_filter]
    simp [hc, Nat.mul_comm]
  have htwo : ∀ i, (A i).card = 2 :=
    fun i ↦ (sum_eq_sum_iff_of_le hu).mp he i (mem_univ _)
  choose a b _hab heq using fun i ↦ card_eq_two.mp (htwo i)
  refine ⟨f, a, b, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hm : a i ∈ A i := by rw [heq]; simp
    have h := Rank.mem_cell.mp hm
    exact ⟨mem_offered.mp h.1, h.2⟩
  · have hm : b i ∈ A i := by rw [heq]; simp
    have h := Rank.mem_cell.mp hm
    exact ⟨mem_offered.mp h.1, h.2⟩
  · have h := hle i
    rw [htwo, heq, image_insert, image_singleton] at h
    exact h

end Rota.TwoRows
