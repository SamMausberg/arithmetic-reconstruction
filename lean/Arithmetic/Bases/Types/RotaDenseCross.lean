import Arithmetic.Bases.Types.RotaDenseQuota

/-! # Columns correcting the type discrepancies and their charge to each template -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

variable {α κ E : Type*} [DecidableEq α] [DecidableEq κ] [Fintype E]
    {R : Rank α} {n k h s : ℕ} {c : α → κ} {a : κ → ℕ}
    {A : Mix R c a n k s h} {B : Flow A E}

def Flow.out (B : Flow A E) (i : Fin h) := tally B.src i (fun _ ↦ 1)
def Flow.inc (B : Flow A E) (i : Fin h) := tally B.dst i (fun _ ↦ 1)
def Flow.deg (B : Flow A E) (i : Fin h) := B.out i + B.inc i

lemma Flow.small_deg (p : Size n k h) (B : Flow A E) (i : Fin h) :
    10*k*B.deg i ≤ A.N i := by
  have hk : 10 ≤ k := by have := p.large; omega
  have h1 : 10*k ≤ k^12 := calc
    10*k ≤ k*k := Nat.mul_le_mul_right _ hk
    _ = k^2 := (pow_two k).symm
    _ ≤ _ := Nat.pow_le_pow_right p.pos (by decide)
  exact (Nat.mul_le_mul_right _ h1).trans (B.degree i)

lemma Flow.inc_le (p : Size n k h) (B : Flow A E) (i : Fin h) : B.inc i ≤ A.N i :=
  (Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (Nat.mul_pos
    (by decide : 0 < 10) p.pos)).trans (B.small_deg p i))

structure Crossing (B : Flow A E) where
  X : E → Finset α
  Z : E → Finset α
  left : ∀ e, X e ⊆ A.M (B.src e)
  right : ∀ e, Z e ⊆ A.M (B.dst e)
  apart : ∀ e, Disjoint (X e) (Z e)
  send : ∀ e u, ((X e).filter (fun x ↦ c x = u)).card =
      if B.tag e = u then B.cnt e else 0
  quota : ∀ e, Quota c a (X e ∪ Z e)
  loss : ∀ (P : Projection R n) (D : ∀ i, Pick P (A.M i)) e,
    credit (D (B.src e)).D (X e) + credit (D (B.dst e)).D (Z e) ≤
      P.r (X e ∪ Z e) + 2*((D (B.src e)).t + (D (B.dst e)).t)

lemma crossing [Fintype κ] (p : Size n k h) (hr : Bound R n) (ha : ∀ u, n ≤ k*a u)
    (B : Flow A E) : Nonempty (Crossing B) := by
  have h (e : E) : ∃ X Z : Finset α, X ⊆ A.M (B.src e) ∧ Z ⊆ A.M (B.dst e) ∧
      Disjoint X Z ∧ (∀ u, (X.filter (fun x ↦ c x = u)).card =
      if B.tag e = u then B.cnt e else 0) ∧ Quota c a (X ∪ Z) ∧
      ∀ (P : Projection R n) (D : ∀ i, Pick P (A.M i)),
        credit (D (B.src e)).D X + credit (D (B.dst e)).D Z ≤
        P.r (X ∪ Z) + 2*((D (B.src e)).t + (D (B.dst e)).t) := by
    let i := B.src e
    let j := B.dst e
    let U := (A.M i).filter (fun x ↦ c x = B.tag e)
    have hm : B.cnt e ≤ U.card := by
      have he := p.extra (A.ample i (B.tag e))
      exact (B.small e).trans ((Nat.le_add_left _ _).trans he)
    obtain ⟨X,_,hx,hs⟩ := exists_subsuperset_card_eq (empty_subset U) (Nat.zero_le _) hm
    have hx' : X ⊆ A.M i := hx.trans (filter_subset _ _)
    have hf (u : κ) : (X.filter (fun x ↦ c x = u)).card =
        if B.tag e = u then B.cnt e else 0 := by
      by_cases hu : B.tag e = u
      · rw [if_pos hu,filter_eq_self.mpr (fun _ h ↦ (mem_filter.mp (hx h)).2.trans hu),hs]
      · rw [if_neg hu]
        exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x h ↦
          hu ((mem_filter.mp (hx (mem_filter.mp h).1)).2.symm.trans (mem_filter.mp h).2))
    obtain ⟨Y,hy,hc,hd,hw,hw'⟩ := exchange hr (A.base i) (A.base j) hx'
    let b (u : κ) := a u - (X.filter (fun x ↦ c x = u)).card
    have hu (u : κ) : b u ≤ ((A.M j \ Y).filter (fun x ↦ c x = u)).card := by
      refine le_trans ?_ (filter_remove _ _ _)
      have hi := p.extra (A.ample j u)
      have hl := B.small e
      unfold b
      omega
    obtain ⟨Z,_,hz,hq⟩ := fill (empty_subset (A.M j \ Y)) (by simp) hu
    have ha' : Disjoint X Z := hd.mono_right hz
    refine ⟨X,Z,hx',hz.trans sdiff_subset,ha',hf,?_,fun _ D ↦
      exchange_cost (D i) (D j) hx' hy hw hw' hz⟩
    intro u
    rw [filter_union,card_union_of_disjoint (ha'.mono (filter_subset _ _) (filter_subset _ _)),
      hq u]
    exact Nat.add_sub_of_le ((card_filter_le _ _).trans
      (hs.le.trans ((B.small e).trans (p.slice (ha u)))))
  choose X Z hx hz hd hf hq hl using h
  exact ⟨X,Z,hx,hz,hd,hf,hq,fun P D e ↦ hl e P D⟩

lemma tally_add (idx : E → Fin h) (i : Fin h) (f g : E → ℕ) :
    tally idx i f + tally idx i g = tally idx i (fun e ↦ f e + g e) := by
  unfold tally
  rw [← sum_add_distrib]
  exact sum_congr rfl fun e _ ↦ by split <;> simp

lemma tally_const_le (idx : E → Fin h) (i : Fin h) (f : E → ℕ) (hf : ∀ e, f e ≤ 1) :
    tally idx i f ≤ tally idx i (fun _ ↦ 1) := by
  apply sum_le_sum
  intro e _
  split
  · exact hf e
  · exact le_rfl

lemma tally_credits (idx : E → Fin h) (i : Fin h) (T : Finset α) (X : E → Finset α) :
    ∑ x ∈ T, tally idx i (fun e ↦ if x ∈ X e then 1 else 0) =
      tally idx i (fun e ↦ credit T (X e)) := by
  unfold tally
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [sum_ite_irrel,sum_const_zero,sum_boole,Nat.cast_id]
  change _ = if idx e = i then credit T (X e) else 0
  rw [credit,inter_comm]
  rfl

lemma tally_types (idx : E → Fin h) (i : Fin h) (u : κ) (X : E → Finset α)
    (hx : ∀ e, X e ⊆ A.M (idx e)) :
    ∑ x ∈ (A.M i).filter (fun x ↦ c x = u), tally idx i (fun e ↦ if x ∈ X e then 1 else 0) =
      tally idx i (fun e ↦ ((X e).filter (fun x ↦ c x = u)).card) := by
  rw [tally_credits]
  apply sum_congr rfl
  intro e _
  by_cases hi : idx e = i
  · subst i
    simp only [if_true,credit]
    congr 1
    ext x
    simp
    exact fun h _ ↦ hx e h
  · simp [hi]

def Crossing.charge (C : Crossing B) (i : Fin h) (x : α) :=
  tally B.src i (fun e ↦ if x ∈ C.X e then 1 else 0) +
    tally B.dst i (fun e ↦ if x ∈ C.Z e then 1 else 0)

lemma Crossing.cap (C : Crossing B) (i : Fin h) (x : α) : C.charge i x ≤ B.deg i :=
  Nat.add_le_add (tally_const_le _ _ _ (by intro; split <;> decide))
    (tally_const_le _ _ _ (by intro; split <;> decide))

lemma Crossing.debit (C : Crossing B) (i : Fin h) (u : κ) :
    ∑ x ∈ (A.M i).filter (fun x ↦ c x = u), C.charge i x =
      tally B.src i (fun e ↦ if B.tag e = u then B.cnt e else 0) +
      tally B.dst i (fun e ↦ ((C.Z e).filter (fun x ↦ c x = u)).card) := by
  unfold charge
  rw [sum_add_distrib,tally_types _ _ _ _ C.left,tally_types _ _ _ _ C.right]
  simp_rw [C.send]

lemma Crossing.consume (C : Crossing B) (i : Fin h) (u : κ) :
    A.debit i u + B.inc i * a u =
      A.N i * a u + ∑ x ∈ (A.M i).filter (fun x ↦ c x = u), C.charge i x := by
  have h : tally B.dst i (fun e ↦ if B.tag e = u then B.cnt e else 0) +
      tally B.dst i (fun e ↦ ((C.Z e).filter (fun x ↦ c x = u)).card) = B.inc i * a u := by
    rw [tally_add,Flow.inc,← tally_mul]
    congr 1
    funext e
    rw [← C.send,← card_union_of_disjoint ((C.apart e).mono (filter_subset _ _)
      (filter_subset _ _)),← filter_union]
    exact C.quota e u
  have hc := C.debit i u
  rw [← h,← add_assoc,B.balance,hc,add_assoc]

end Rota.Dense
