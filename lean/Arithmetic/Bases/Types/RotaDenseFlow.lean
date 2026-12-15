import Arithmetic.Bases.Types.RotaDenseSize

/-! # Splitting the total discrepancies into sparse transfers -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense

universe v
variable {α E : Type*} {κ : Type v} [DecidableEq α] [DecidableEq κ] [Fintype E]
    {R : Binary.Rank α} {n k h s : ℕ} {c : α → κ} {a : κ → ℕ}

def tally (idx : E → Fin h) (i : Fin h) (f : E → ℕ) :=
  ∑ e, if idx e = i then f e else 0

lemma sum_tally (idx : E → Fin h) (f : E → ℕ) : ∑ i, tally idx i f = ∑ e, f e := by
  unfold tally
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq]

lemma tally_mul (idx : E → Fin h) (i : Fin h) (v : ℕ) :
    tally idx i (fun _ ↦ v) = tally idx i (fun _ ↦ 1) * v := by
  unfold tally
  rw [sum_mul]
  simp

def Mix.debit (A : Mix R c a n k s h) (i : Fin h) (u : κ) :=
  ∑ x ∈ (A.M i).filter (fun x ↦ c x = u), A.f i x

structure Flow (A : Mix R c a n k s h) (E : Type*) [Fintype E] where
  src : E → Fin h
  dst : E → Fin h
  tag : E → κ
  cnt : E → ℕ
  small : ∀ e, cnt e ≤ chunk n k
  degree : ∀ i, k^12 * (tally src i (fun _ ↦ 1) + tally dst i (fun _ ↦ 1)) ≤ A.N i
  balance : ∀ i u, A.debit i u + tally dst i (fun e ↦ if tag e = u then cnt e else 0) =
      A.N i * a u + tally src i (fun e ↦ if tag e = u then cnt e else 0)

lemma Mix.debit_sum [Fintype α] (A : Mix R c a n k s h) (u : κ)
    (hb : (univ.filter (fun x ↦ c x = u)).card = n) :
    ∑ i, A.debit i u = ∑ i, A.N i * a u := by
  have he (i : Fin h) : A.debit i u = ∑ x ∈ univ.filter (fun x ↦ c x = u),
      if x ∈ A.M i then A.f i x else 0 := by
    rw [← sum_filter,filter_filter]
    apply sum_congr _ (fun _ _ ↦ rfl)
    ext
    simp [and_comm]
  simp_rw [he]
  rw [sum_comm,← sum_mul,A.count]
  calc _
      = ∑ _x ∈ univ.filter (fun x ↦ c x = u), a u := sum_congr rfl fun x hx ↦ by
        rw [A.exact_f,(mem_filter.mp hx).2]
    _ = _ := by rw [sum_const,hb,smul_eq_mul]

private lemma transportation (v w : Fin h → ℕ) (hs : ∑ i, v i = ∑ i, w i) :
    ∃ C : Fin h → Fin h → ℕ, (∀ i, ∑ j, C i j = v i) ∧ (∀ j, ∑ i, C i j = w j) := by
  let X := Σ i, Fin (v i)
  let Y := Σ j, Fin (w j)
  let g : X ≃ Y := Fintype.equivOfCardEq (by simp [X,Y,Fintype.card_sigma,hs])
  let C (i j : Fin h) := ∑ x : X, if x.fst = i then if (g x).fst = j then 1 else 0 else 0
  have hf (m : Fin h → ℕ) (i : Fin h) :
      (∑ x : (Σ l, Fin (m l)), if x.fst = i then 1 else 0) = m i := by
    rw [Fintype.sum_sigma]
    rw [sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  refine ⟨C,fun i ↦ ?_,fun j ↦ ?_⟩
  · unfold C
    rw [sum_comm]
    simp only [sum_ite_irrel,sum_const_zero,Fintype.sum_ite_eq]
    exact hf v i
  · unfold C
    rw [sum_comm]
    simp only [Fintype.sum_ite_eq]
    exact (Fintype.sum_equiv g _ (fun x ↦ if x.fst = j then 1 else 0)
      (fun _ ↦ rfl)).trans (hf w j)

private lemma transport_dist (v w : Fin h → ℕ) (hs : ∑ i, v i = ∑ i, w i) :
    ∃ C : Fin h → Fin h → ℕ, (∀ i, ∑ j, C i j = v i - w i) ∧
      (∀ j, ∑ i, C i j = w j - v j) := by
  apply transportation
  have he (i : Fin h) : v i - w i + w i = w i - v i + v i := by omega
  have hh := sum_congr (s₁ := univ) rfl fun i _ ↦ he i
  rw [sum_add_distrib,sum_add_distrib,hs] at hh
  exact Nat.add_right_cancel hh

variable [Fintype κ]

abbrev Transfers (C : κ → Fin h → Fin h → ℕ) (L : ℕ) :=
  Σ z : κ × Fin h × Fin h, Option (Fin (C z.1 z.2.1 z.2.2 / L))

def amount {C : κ → Fin h → Fin h → ℕ} {L : ℕ} (e : Transfers C L) : ℕ :=
  match e.2 with
  | some _ => L
  | none => C e.1.1 e.1.2.1 e.1.2.2 % L

omit [Fintype κ] [DecidableEq κ] in
lemma amount_le {C : κ → Fin h → Fin h → ℕ} {L : ℕ} (hl : 0 < L)
    (e : Transfers C L) : amount e ≤ L := by
  unfold amount
  split
  · exact le_rfl
  · exact (Nat.mod_lt _ hl).le

omit [Fintype κ] [DecidableEq κ] in
lemma amount_sum (C : κ → Fin h → Fin h → ℕ) (L : ℕ) (u : κ) (i j : Fin h) :
    ∑ y, amount (C := C) (L := L) ⟨(u,i,j),y⟩ = C u i j := by
  rw [Fintype.sum_option]
  simp only [amount,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  rw [mul_comm,Nat.mod_add_div]

private lemma source (C : κ → Fin h → Fin h → ℕ) (L : ℕ) (u : κ) (i : Fin h) :
    tally (fun e : Transfers C L ↦ e.1.2.1) i
      (fun e ↦ if e.1.1 = u then amount e else 0) = ∑ j, C u i j := by
  unfold tally
  rw [Fintype.sum_sigma,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,sum_ite_irrel,sum_const_zero,Fintype.sum_ite_eq']
  rw [sum_eq_single u]
  · simp only [if_true]
    exact sum_congr rfl fun _ _ ↦ amount_sum C L _ _ _
  · intro v _ hv; simp [hv]
  · simp

private lemma target (C : κ → Fin h → Fin h → ℕ) (L : ℕ) (u : κ) (j : Fin h) :
    tally (fun e : Transfers C L ↦ e.1.2.2) j
      (fun e ↦ if e.1.1 = u then amount e else 0) = ∑ i, C u i j := by
  unfold tally
  rw [Fintype.sum_sigma,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,sum_ite_irrel,sum_const_zero,Fintype.sum_ite_eq']
  rw [sum_eq_single u]
  · simp only [if_true]
    exact sum_congr rfl fun _ _ ↦ amount_sum C L _ _ _
  · intro v _ hv; simp [hv]
  · simp

omit [DecidableEq κ] in
private lemma source_count (C : κ → Fin h → Fin h → ℕ) (L : ℕ) (i : Fin h) :
    tally (fun e : Transfers C L ↦ e.1.2.1) i (fun _ ↦ 1) =
      ∑ u, ∑ j, (C u i j / L + 1) := by
  unfold tally
  rw [Fintype.sum_sigma,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,sum_ite_irrel,sum_const_zero,Fintype.sum_ite_eq',sum_const,
    card_univ,Fintype.card_option,Fintype.card_fin,smul_eq_mul,mul_one]

omit [DecidableEq κ] in
private lemma target_count (C : κ → Fin h → Fin h → ℕ) (L : ℕ) (j : Fin h) :
    tally (fun e : Transfers C L ↦ e.1.2.2) j (fun _ ↦ 1) =
      ∑ u, ∑ i, (C u i j / L + 1) := by
  unfold tally
  rw [Fintype.sum_sigma,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,sum_ite_irrel,sum_const_zero,Fintype.sum_ite_eq',sum_const,
    card_univ,Fintype.card_option,Fintype.card_fin,smul_eq_mul,mul_one]

theorem flow [Fintype α] (p : Size n k h) (A : Mix R c a n k s h)
    (ht : Fintype.card κ ≤ k) (hb : ∀ u, (univ.filter (fun x ↦ c x = u)).card = n) :
    ∃ (E : Type v) (_ : Fintype E), Nonempty (Flow A E) := by
  choose C hC hD using fun u ↦ transport_dist _ _ (A.debit_sum u (hb u))
  let L := chunk n k
  refine ⟨Transfers C L,inferInstance,⟨⟨fun e ↦ e.1.2.1,fun e ↦ e.1.2.2,fun e ↦ e.1.1,
    amount,fun e ↦ amount_le p.chunk_pos e,?_,?_⟩⟩⟩
  · intro i
    rw [source_count,target_count,← sum_add_distrib]
    have hd (u : κ) := A.near i u
    have he (u : κ) :
        k^13 * ((∑ j, (C u i j / L + 1)) + (∑ j, (C u j i / L + 1))) ≤ A.N i := by
      let v := A.debit i u
      let w := A.N i * a u
      have hm : k^17 * (v-w+(w-v)) ≤ n*A.N i := hd u
      have hl : k^17 * ∑ j, C u i j ≤ n*A.N i := by
        rw [hC]
        exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hm
      have hr : k^17 * ∑ j, C u j i ≤ n*A.N i := by
        rw [hD]
        exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans hm
      have hx := p.cost (Fintype.card_fin h) (A.many i) (C u i) hl
      have hy := p.cost (Fintype.card_fin h) (A.many i) (fun j ↦ C u j i) hr
      dsimp only at hy
      rw [mul_assoc] at hx hy
      rw [mul_add]
      unfold L
      omega
    have ha := sum_le_sum (s := univ) (fun u _ ↦ he u)
    rw [← mul_sum,sum_const,card_univ,smul_eq_mul,show k^13=k*k^12 by ring,mul_assoc] at ha
    exact Nat.le_of_mul_le_mul_left (ha.trans (Nat.mul_le_mul_right _ ht)) p.pos
  · intro i u
    rw [source,target,hC,hD]
    omega

end Rota.Dense
