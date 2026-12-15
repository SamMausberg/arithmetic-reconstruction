import Arithmetic.Bases.Types.RotaDenseCross

/-! # Completing each group after prescribing a block of arbitrary columns -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

variable {α κ E : Type*} [DecidableEq α] [DecidableEq κ] [Fintype E]
    {R : Rank α} {n k h s : ℕ} {c : α → κ} {a : κ → ℕ}
    {A : Mix R c a n k s h} {B : Flow A E}

def blocks (N k : ℕ) := N / (10*k)

def Flow.slots (B : Flow A E) (i : Fin h) := A.N i - B.inc i

def Flow.tax (B : Flow A E) (i : Fin h) := 2 * B.deg i + h

lemma Flow.reserve (p : Size n k h) (B : Flow A E) (i : Fin h) :
    2*k*(B.deg i + blocks (A.N i) k) ≤ A.N i := by
  have h1 := B.small_deg p i
  have h2 : 10*k*blocks (A.N i) k ≤ A.N i := Nat.mul_div_le _ _
  rw [mul_assoc] at h1 h2
  rw [mul_add,mul_assoc,mul_assoc]
  omega

lemma Flow.reserved (p : Size n k h) (B : Flow A E) (i : Fin h) :
    blocks (A.N i) k ≤ B.slots i := by
  have ht := B.reserve p i
  have hh := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0<2) p.pos)).trans ht
  unfold Flow.slots
  unfold Flow.deg at hh
  omega

lemma Flow.tax_limit (p : Size n k h) (B : Flow A E) (i : Fin h) :
    k^12 * B.tax i ≤ 3 * A.N i := by
  have h1 : k^12 * B.deg i ≤ A.N i := B.degree i
  have h2 := p.slot (A.many i) (by decide : 12 ≤ 90)
  rw [tax,mul_add,mul_left_comm]
  omega

lemma Flow.sum_slots (p : Size n k h) (B : Flow A E) :
    (∑ i, B.slots i) + Fintype.card E = n := by
  have hi : ∑ i, B.inc i = Fintype.card E := by
    unfold inc
    rw [sum_tally,sum_const,card_univ,smul_eq_mul,mul_one]
  rw [← hi,← sum_add_distrib]
  refine Eq.trans ?_ A.count
  exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (B.inc_le p i)

def Balanced (c : α → κ) (a : κ → ℕ) (X : Finset α) {ι : Type*}
    (V : ι → Finset α) : Prop := (∀ j, V j ⊆ X) ∧ ∀ j, Quota c a (V j)

lemma Crossing.around (p : Size n k h) (C : Crossing B) (i : Fin h)
    (V : Fin (blocks (A.N i) k) → Finset α) (x : α) (hx : x ∈ A.M i) :
    C.charge i x + freq V x ≤ A.f i x ∧
    A.f i x ≤ (B.slots i - blocks (A.N i) k) + (C.charge i x + freq V x) := by
  have hn := B.reserve p i
  have hl := A.lo i x hx
  have hu := A.hi i x hx
  have hp := Nat.mul_pos (by decide : 0<2) p.pos
  have h1 := Nat.le_of_mul_le_mul_left (hn.trans hl) hp
  have h2 : A.f i x + (B.deg i + blocks (A.N i) k) ≤ A.N i :=
    Nat.le_of_mul_le_mul_left (by rw [mul_add]; exact (Nat.add_le_add_left hn _).trans hu) hp
  have h3 := C.cap i x
  have h4 := (freq_le V x).trans_eq (Fintype.card_fin _)
  unfold Flow.slots
  unfold Flow.deg at h1 h2 h3
  omega

lemma ordinary [Fintype κ] (p : Size n k h) (C : Crossing B) (i : Fin h)
    (V : Fin (blocks (A.N i) k) → Finset α) (hv : Balanced c a (A.M i) V) :
    ∃ W : Fin (B.slots i) → Finset α, Balanced c a (A.M i) W ∧
      (∀ x ∈ A.M i, freq W x + C.charge i x = A.f i x) ∧
      ∀ (P : Projection R n) (D : Pick P (A.M i)) (l : ℕ),
        (∑ j, credit D.D (V j)) + l ≤ ∑ j, P.r (V j) →
        (∑ j, credit D.D (W j)) + l ≤ ∑ j, P.r (W j) := by
  let r := blocks (A.N i) k
  let m := B.slots i - r
  let g (x : α) := A.f i x - (C.charge i x + freq V x)
  have he (x : α) (hx : x ∈ A.M i) : g x + (C.charge i x + freq V x) = A.f i x :=
    Nat.sub_add_cancel (C.around p i V x hx).1
  have hg (x : α) (hx : x ∈ A.M i) : g x ≤ m :=
    Nat.sub_le_iff_le_add.mpr (C.around p i V x hx).2
  have hm : m + r = B.slots i := Nat.sub_add_cancel (B.reserved p i)
  have hs (u : κ) : ∑ x ∈ (A.M i).filter (fun x ↦ c x = u), g x = m * a u := by
    let T := (A.M i).filter (fun x ↦ c x = u)
    have h1 : ∑ x ∈ T, (g x + (C.charge i x + freq V x)) = A.debit i u :=
      sum_congr rfl fun x hx ↦ he x (mem_filter.mp hx).1
    have h2 := C.consume i u
    have h3 : (m + r + B.inc i) * a u = A.N i * a u := by
      rw [hm,Flow.slots,Nat.sub_add_cancel (B.inc_le p i)]
    rw [add_mul,add_mul] at h3
    unfold T at h1
    rw [sum_add_distrib,sum_add_distrib,sum_quota_freq _ hv.1 hv.2,Fintype.card_fin] at h1
    unfold r at h3
    omega
  obtain ⟨U,hu,hq,hc⟩ := quota_sequence (A.M i) m g hg hs
  let Y := Sum.elim U V
  let e : Fin (B.slots i) ≃ (Fin m ⊕ Fin r) :=
    Fintype.equivOfCardEq (by simp [hm])
  refine ⟨Y ∘ e,⟨fun j ↦ ?_,fun j ↦ ?_⟩,?_,?_⟩
  · unfold Function.comp
    cases e j with
    | inl j => exact hu j
    | inr j => exact hv.1 j
  · unfold Function.comp
    cases e j with
    | inl j => exact hq j
    | inr j => exact hv.2 j
  · intro x hx
    have hh : freq (Y ∘ e) x = freq U x + freq V x := by
      unfold freq
      exact (Fintype.sum_equiv e _ (fun j ↦ if x ∈ Y j then (1:ℕ) else 0)
        (fun _ ↦ rfl)).trans (Fintype.sum_sum_type _)
    rw [hh,hc x hx]
    have := he x hx
    omega
  · intro P D l hl
    have hj (f : Finset α → ℕ) :
        ∑ j, f ((Y ∘ e) j) = (∑ j, f (U j)) + ∑ j, f (V j) :=
      (Fintype.sum_equiv e _ (fun j ↦ f (Y j)) (fun _ ↦ rfl)).trans
        (Fintype.sum_sum_type _)
    rw [hj (credit D.D),hj P.r,add_assoc]
    exact Nat.add_le_add (sum_le_sum fun _ _ ↦ credit_le D _) hl

end Rota.Dense
