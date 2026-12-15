import Arithmetic.Bases.Types.RotaSageGrowth
import Arithmetic.Bases.Types.RotaSageDivision

/-!
# A sufficient certificate for repeated bases

The data mention only the labels of the first basis, sizes of blocks
and the multiplicities of subsequent batches. Every refining step
can be implemented without access to the subsequent bases.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Sage
open Binary Repeat

variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

/-- One level of the block construction. -/
structure Level (α : Type*) where
  Col : Type
  finite : Fintype Col
  used : Nonempty Col
  width : Col → ℕ
  items : Col → Finset α

attribute [instance] Level.finite Level.used

structure Good (C : Finset α) (s : ℕ) (L : Level α) : Prop where
  size : ∑ i, L.width i = C.card
  sub : ∀ i, L.items i ⊆ C
  fill : ∀ i, (L.items i).card + L.width i * s = C.card
  count : ∀ x ∈ C, freq L.items x + s = Fintype.card L.Col

structure Refinement (C : Finset α) (L M : Level α) (a : ℕ) (f : M.Col → L.Col) : Prop where
  width : ∀ i, (∑ j with f j = i, M.width j) = L.width i
  sub : ∀ j, M.items j ⊆ L.items (f j)
  safe : Safe C L.items M.items f
  room : Fintype.card L.Col + a ≤ Fintype.card M.Col

inductive Certificate (C : Finset α) (a : κ → ℕ) : Finset κ → Level α → Prop
  | start (L : Level α) (h : Good C 0 L) : Certificate C a ∅ L
  | next {S L} (h : Certificate C a S L) (k : κ) (hk : k ∉ S)
      (M : Level α) (f : M.Col → L.Col) (hstep : Refinement C L M (a k) f)
      (hgood : Good C (∑ i ∈ insert k S, a i) M) : Certificate C a (insert k S) M

variable {R : Rank α} {n : ℕ} {a : κ → ℕ} {C : Finset α} {B : κ → Finset α}
    {S : Finset κ} {L M : Level α} {k : κ} {f : M.Col → L.Col}

lemma Certificate.good (h : Certificate C a S L) : Good C (∑ i ∈ S, a i) L := by
  cases h with
  | start _ h => simpa using h
  | next _ _ _ _ _ _ hgood => exact hgood

def Placed (R : Rank α) (n : ℕ) (B : κ → Finset α) (a : κ → ℕ) (S : Finset κ)
    (L : Level α) : Prop :=
  ∃ V : κ → L.Col → Finset α,
    (∀ i ∈ S, Allocation (B i) (V i) (a i) L.width) ∧
    ∀ j, R (L.items j ∪ S.biUnion (fun i ↦ V i j)) = n

lemma Placed.extend (hr : Bound R n) (hC : Basis R n C) (hB : Basis R n (B k))
    (old : Good C (∑ i ∈ S, a i) L) (hk : k ∉ S)
    (step : Refinement C L M (a k) f) (new : Good C (∑ i ∈ insert k S, a i) M)
    (h : Placed R n B a S L) : Placed R n B a (insert k S) M := by
  obtain ⟨V,hV,hfull⟩ := h
  choose W hW hkeep using fun i : ↥S ↦ (hV _ i.property).divide step.width
  let Z (i : κ) := if hi : i ∈ S then W ⟨i,hi⟩ else fun _ ↦ ∅
  have hz (i : κ) (hi : i ∈ S) : Z i = W ⟨i,hi⟩ := dif_pos hi
  let U (j : L.Col) := S.biUnion fun i ↦ V i j
  let T (j : M.Col) := S.biUnion fun i ↦ Z i j
  have keep (i : L.Col) (x : α) (hx : x ∈ U i) : ∃ j, f j = i ∧ x ∈ T j := by
    obtain ⟨l,hl,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,hj'⟩ := hkeep ⟨l,hl⟩ i x hx'
    exact ⟨j,hj,mem_biUnion.mpr ⟨l,hl,by rw [hz l hl]; exact hj'⟩⟩
  let r := Fintype.card M.Col - (Fintype.card L.Col + a k)
  have hc : Fintype.card M.Col = Fintype.card L.Col + r + a k := by
    have := step.room
    unfold r
    omega
  have hf (x : α) (hx : x ∈ C) : freq M.items x = freq L.items x + r := by
    have h₁ := old.count x hx
    have h₂ := new.count x hx
    rw [sum_insert hk] at h₂
    omega
  let P (j : M.Col) := M.items j ∪ T j
  have cov : Covers R n P (Fintype.card L.Col + r) := by
    intro F
    have hh (j : L.Col) : (R.contract F) (L.items j ∪ U j) = n - R F :=
      rank_project (hfull j) hr F
    have hh' := growth_with_old (R.contract F) old.sub step.sub step.safe hf keep
    simp only [hh,rank_project hC.rank hr F,sum_const,card_univ,smul_eq_mul] at hh'
    rw [add_mul]
    exact hh'
  have small (j : M.Col) : (P j).card + M.width j * a k ≤ n := by
    have hh : (T j).card ≤ M.width j * ∑ i ∈ S, a i := by
      rw [mul_sum]
      refine card_biUnion_le.trans (sum_le_sum fun i hi ↦ ?_)
      rw [hz i hi]
      exact ((hW ⟨i,hi⟩).size j).le
    have hq := new.fill j
    rw [sum_insert hk,mul_add,hC.size] at hq
    have hp : (P j).card ≤ (M.items j).card + (T j).card := card_union_le _ _
    omega
  obtain ⟨Q,hQ,hQ'⟩ := complete_variable hr hB cov hc (new.size.trans hC.size) small
  let V' (i : κ) := if i = k then Q else Z i
  refine ⟨V',?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simpa [V'] using hQ
    · have hne : i ≠ k := fun hki ↦ hk (hki ▸ hi)
      simpa [V',hne,hz i hi] using hW ⟨i,hi⟩
  · intro j
    have he : (insert k S).biUnion (fun i ↦ V' i j) = Q j ∪ T j := by
      rw [biUnion_insert]
      have h1 : V' k j = Q j := by simp [V']
      rw [h1]
      congr 1
      apply biUnion_congr rfl
      intro i hi
      have hne : i ≠ k := fun hki ↦ hk (hki ▸ hi)
      simp [V',hne]
    rw [he,union_comm (Q j),← union_assoc]
    exact hQ' j

lemma Certificate.placed (h : Certificate C a S L) (hr : Bound R n) (hC : Basis R n C)
    (hB : ∀ i, Basis R n (B i)) : Placed R n B a S L := by
  induction h with
  | start L h =>
    refine ⟨fun _ _ ↦ ∅,by simp,?_⟩
    intro j
    have he : L.items j = C :=
      eq_of_subset_of_card_le (h.sub j) (by simpa using (h.fill j).ge)
    simp [he,hC.rank]
  | next cert k hk M f hstep hgood ih =>
    exact ih.extend hr hC (hB k) cert.good hk hstep hgood

end Rota.Sage
