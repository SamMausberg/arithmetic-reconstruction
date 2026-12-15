import Arithmetic.Bases.Types.RotaDenseDef
import Arithmetic.Bases.Types.RotaDenseRound
import Arithmetic.Bases.Types.RotaDenseOrdinary

/-! # Joining the ordinary and correction columns in the projected rank test -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

variable {α κ τ E : Type*} [DecidableEq α] [DecidableEq κ] [Fintype E]
    {R : Rank α} {n k h s : ℕ} {c : α → κ} {a : κ → ℕ}
    {A : Mix R c a n k s h} {B : Flow A E}

lemma sum_idx (idx : E → Fin h) (f : Fin h → E → ℕ) :
    ∑ i, tally idx i (f i) = ∑ e, f (idx e) e := by
  unfold tally
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq]

lemma weighted_idx (idx : E → Fin h) (f : Fin h → ℕ) :
    ∑ i, tally idx i (fun _ ↦ 1) * f i = ∑ e, f (idx e) := by
  simp_rw [← tally_mul]
  exact sum_idx idx (fun i _ ↦ f i)

def Crossing.V (C : Crossing B) (e : E) := C.X e ∪ C.Z e

lemma Crossing.total (C : Crossing B) (x : α) : ∑ i, C.charge i x = freq C.V x := by
  unfold charge freq V
  rw [sum_add_distrib,sum_tally,sum_tally,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have hh : x ∈ C.X e → x ∉ C.Z e := fun hx ↦ disjoint_left.mp (C.apart e) hx
  by_cases hx : x ∈ C.X e
  · simp [hx,hh hx]
  · simp [hx]

lemma Crossing.off (C : Crossing B) (i : Fin h) (x : α) (hx : x ∉ A.M i) :
    C.charge i x = 0 := by
  have h1 : tally B.src i (fun e ↦ if x ∈ C.X e then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro e _
    by_cases he : B.src e = i
    · subst i
      simp [show x ∉ C.X e from fun h ↦ hx (C.left e h)]
    · simp [he]
  have h2 : tally B.dst i (fun e ↦ if x ∈ C.Z e then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro e _
    by_cases he : B.dst e = i
    · subst i
      simp [show x ∉ C.Z e from fun h ↦ hx (C.right e h)]
    · simp [he]
  rw [charge,h1,h2,add_zero]

lemma Crossing.due (C : Crossing B) (P : Projection R n) (D : ∀ i, Pick P (A.M i)) :
    ∑ i, ∑ x ∈ (D i).D, C.charge i x ≤ (∑ e, P.r (C.V e)) + ∑ i, 2*B.deg i*(D i).t := by
  have hx (i : Fin h) : ∑ x ∈ (D i).D, C.charge i x =
      tally B.src i (fun e ↦ credit (D i).D (C.X e)) +
      tally B.dst i (fun e ↦ credit (D i).D (C.Z e)) := by
    unfold charge
    rw [sum_add_distrib,tally_credits,tally_credits]
  simp_rw [hx]
  rw [sum_add_distrib,sum_idx B.src (fun i e ↦ credit (D i).D (C.X e)),
    sum_idx B.dst (fun i e ↦ credit (D i).D (C.Z e)),← sum_add_distrib]
  have hu : ∑ i, 2*B.deg i*(D i).t = ∑ e, 2*((D (B.src e)).t+(D (B.dst e)).t) := by
    simp only [mul_assoc,Flow.deg,Flow.out,Flow.inc,add_mul]
    rw [← mul_sum,← mul_sum,sum_add_distrib,weighted_idx _ (fun i ↦ (D i).t),
      weighted_idx _ (fun i ↦ (D i).t),sum_add_distrib]
  rw [hu,← sum_add_distrib]
  exact sum_le_sum fun e _ ↦ C.loss P D e

variable (C : Crossing B) (W : ∀ i, Fin (B.slots i) → Finset α)

abbrev Index (B : Flow A E) := (Σ i, Fin (B.slots i)) ⊕ E

def join : Index B → Finset α := Sum.elim (fun y ↦ W y.1 y.2) C.V

lemma sum_join (f : Finset α → ℕ) :
    ∑ j, f (join C W j) = (∑ i, ∑ j, f (W i j)) + ∑ e, f (C.V e) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  rfl

lemma join_size (p : Size n k h) : Fintype.card (Index B) = n := by
  rw [Fintype.card_sum,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact B.sum_slots p

lemma join_freq (hw : ∀ i, Balanced c a (A.M i) (W i))
    (hf : ∀ i x, x ∈ A.M i → freq (W i) x + C.charge i x = A.f i x)
    (x : α) : freq (join C W) x = a (c x) := by
  have hs (i : Fin h) : freq (W i) x + C.charge i x =
      if x ∈ A.M i then A.f i x else 0 := by
    by_cases hx : x ∈ A.M i
    · exact (hf i x hx).trans (if_pos hx).symm
    · have hn (j) : x ∉ W i j := fun h ↦ hx ((hw i).1 j h)
      simp [freq,hn,C.off i x hx,hx]
  have hh := sum_congr (s₁ := univ) rfl (fun i _ ↦ hs i)
  rw [sum_add_distrib,C.total,A.exact_f] at hh
  exact (sum_join C W (fun U ↦ if x ∈ U then 1 else 0)).trans hh

lemma join_rank [Fintype α] (P : Projection R n) (D : ∀ i, Pick P (A.M i))
    (hf : ∀ i x, x ∈ A.M i → freq (W i) x + C.charge i x = A.f i x)
    (hr : ∀ i, (∑ j, credit (D i).D (W i j)) + B.tax i * (D i).t ≤ ∑ j, P.r (W i j)) :
    s*P.q ≤ ∑ j, P.r (join C W j) := by
  have h1 (i : Fin h) :
      (∑ j, credit (D i).D (W i j)) + (∑ x ∈ (D i).D, C.charge i x) =
        ∑ x ∈ (D i).D, A.f i x := by
    have he : ∑ j, credit (D i).D (W i j) = ∑ x ∈ (D i).D, freq (W i) x := by
      unfold freq credit
      rw [sum_comm (γ := α)]
      apply sum_congr rfl
      intro j _
      rw [sum_boole,Nat.cast_id,inter_comm]
      rfl
    rw [he,← sum_add_distrib]
    exact sum_congr rfl (fun x hx ↦ hf i x ((D i).sub hx))
  have h2 := sum_congr (s₁ := univ) rfl fun i _ ↦ h1 i
  rw [sum_add_distrib] at h2
  have h3 := sum_le_sum (s := univ) fun i _ ↦ hr i
  have h4 : ∑ i, B.tax i*(D i).t = (∑ i, 2*B.deg i*(D i).t)+ h*∑ i, (D i).t := by
    simp only [Flow.tax,add_mul,sum_add_distrib,mul_sum]
  rw [sum_add_distrib,h4] at h3
  have h5 := rounding A D
  have h6 := C.due P D
  rw [sum_join C W P.r]
  omega

end Rota.Dense
