import Arithmetic.Bases.Paving.DeltaPaveBasics

/-! Compare counts of admissible moves, and iterate the resulting estimate. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

variable {τ κ : Type*} [Fintype τ] [Fintype κ] {n : ℕ}

lemma transport {U V : Set τ} (move : κ → τ → τ) (hinv : ∀ v, Involutive (move v))
    (W Z : τ → Set κ) (a t : ℕ) (ha : 0 < a)
    (hout : ∀ A ∈ U, a ≤ t * (W A).ncard)
    (hin : ∀ B ∈ V, t * 2^26 * (Z B).ncard ≤ a)
    (h : ∀ A ∈ U, ∀ v ∈ W A, move v A ∈ V ∧ v ∈ Z (move v A)) :
    2^26 * U.ncard ≤ V.ncard := by
  have hh : {p : τ × κ | p.1 ∈ U ∧ p.2 ∈ W p.1}.ncard ≤
      {p : τ × κ | p.1 ∈ V ∧ p.2 ∈ Z p.1}.ncard := by
    refine ncard_le_ncard_of_injOn (fun p ↦ (move p.2 p.1,p.2)) ?_ ?_
    · rintro ⟨A,v⟩ ⟨hA,hv⟩
      exact h A hA v hv
    rintro ⟨A,v⟩ _ ⟨B,w⟩ _ he
    obtain ⟨he,rfl⟩ := Prod.mk.inj he
    exact Prod.ext ((hinv _).injective he) rfl
  rw [count_pairs,count_pairs] at hh
  have hU := Finset.sum_le_sum (s:=U.toFinset) fun A hA ↦ hout A (mem_toFinset.mp hA)
  have hV := Finset.sum_le_sum (s:=V.toFinset) fun B hB ↦ hin B (mem_toFinset.mp hB)
  rw [Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card',← Finset.mul_sum] at hU hV
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    a * (2^26 * U.ncard) = 2^26 * (U.ncard * a) := by ring
    _ ≤ 2^26 * (t * ∑ B ∈ V.toFinset, (Z B).ncard) :=
      Nat.mul_le_mul_left _ (hU.trans (Nat.mul_le_mul_left _ hh))
    _ = t * 2^26 * ∑ B ∈ V.toFinset, (Z B).ncard := by ring
    _ ≤ V.ncard * a := hV
    _ = a * V.ncard := mul_comm _ _

def Scarce (n : ℕ) (Ω : Set τ) (P : τ → Prop) : Prop :=
  2^(26*(n/10)) * {A ∈ Ω | P A}.ncard ≤ Ω.ncard

lemma pressure {Ω : Set τ} {P : τ → Prop} (E : ℕ → τ → Prop)
    (hE : ∀ A ∈ Ω, P A → E (n/10) A)
    (step : ∀ q < n/10, 2^26 * {A ∈ Ω | E (q+1) A}.ncard ≤ {A ∈ Ω | E q A}.ncard) :
    Scarce n Ω P := by
  have hl : {A ∈ Ω | P A} ⊆ {A ∈ Ω | E (n/10) A} := fun A h ↦ ⟨h.1,hE A h.1 h.2⟩
  refine (Nat.mul_le_mul_left _ (ncard_le_ncard hl)).trans ?_
  suffices ∀ k ≤ n/10, 2^(26*k) * {A ∈ Ω | E k A}.ncard ≤ Ω.ncard from this _ le_rfl
  intro k hk
  induction k with
  | zero => simpa using ncard_le_ncard (show {A ∈ Ω | E 0 A} ⊆ Ω from fun _ h ↦ h.1)
  | succ k ih =>
    rw [Nat.mul_succ,pow_add,mul_assoc]
    exact (Nat.mul_le_mul_left _ (step k hk)).trans (ih (by omega))

lemma scarce_family {I : Type*} [Fintype I] {Ω : Set τ} (P : I → τ → Prop)
    (h : ∀ i, Scarce n Ω (P i)) :
    2^(26*(n/10)) * {A ∈ Ω | ∃ i, P i A}.ncard ≤ Fintype.card I * Ω.ncard := by
  let T : Set (I × τ) := {p | p.2 ∈ Ω ∧ P p.1 p.2}
  have hs : {A ∈ Ω | ∃ i, P i A} ⊆ Prod.snd '' T := by
    rintro A ⟨hA,i,hi⟩
    exact ⟨(i,A),⟨hA,hi⟩,rfl⟩
  refine (Nat.mul_le_mul_left _ ((ncard_le_ncard hs).trans ncard_image_le)).trans ?_
  rw [count_prod,Finset.mul_sum]
  exact few (fun i ↦ h i)

end Rota.Delta.Pave
