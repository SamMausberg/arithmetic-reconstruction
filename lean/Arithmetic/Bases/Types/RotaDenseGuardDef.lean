import Arithmetic.Bases.Types.RotaDenseJoin

/-! # Reduction to a sparse prescribed family of protected columns -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

def GuardAssertion (α κ τ : Type*) [DecidableEq α] [Fintype κ]
    [DecidableEq κ] : Prop :=
  ∀ (R : Rank α) (c : α → κ) (a : κ → ℕ) (n k h N b : ℕ) (M : Finset α)
    (P : τ → Projection R n) (D : ∀ z, Pick (P z) M),
    Size n k h → n ≤ 2^(k^4) → n ≤ 3*k*h*N → N ≤ n → k^12*b ≤ 3*N →
    M.card = n → (∀ u, n ≤ k*a u) →
    (∀ u, 2*k^2*a u+n ≤ 2*k^2*(M.filter (fun x ↦ c x = u)).card) →
    ∃ V : Fin (blocks N k) → Finset α, Balanced c a M V ∧
      ∀ z, (∑ j, credit (D z).D (V j)) + b*(D z).t ≤ ∑ j, (P z).r (V j)

variable {α κ τ E : Type*} [DecidableEq α] [Fintype α] [Fintype κ] [DecidableEq κ]
    [Fintype E] {R : Rank α} {n k h s : ℕ} {c : α → κ} {a : κ → ℕ}
    {A : Mix R c a n k s h} {B : Flow A E}

theorem realize_join (g : GuardAssertion α κ τ) (C : Crossing B) (P : τ → Projection R n)
    (p : Size n k h) (hsize : n ≤ 2^(k^4)) (ha : ∀ u, n ≤ k*a u) :
    ∃ V : Fin n → Finset α, (∀ j u, ((V j).filter (fun x ↦ c x = u)).card = a u) ∧
      (∀ x, Repeat.freq V x = a (c x)) ∧
      ∀ z, s * (P z).q ≤ ∑ j, (P z).r (V j) := by
  let D (z : τ) (i : Fin h) := Classical.choice ((P z).pick (A.base i))
  have hn (i : Fin h) : A.N i ≤ n :=
    (single_le_sum (f := A.N) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq A.count
  choose V hv hq using fun i ↦ g R c a n k h (A.N i) (B.tax i) (A.M i) P
    (fun z ↦ D z i) p hsize (A.many i) (hn i) (B.tax_limit p i)
    (A.base i).size ha (A.ample i)
  choose W hw hf hr using fun i ↦ ordinary p C i (V i) (hv i)
  let e : Fin n ≃ Index B := Fintype.equivOfCardEq
    ((Fintype.card_fin _).trans (join_size p).symm)
  refine ⟨join C W ∘ e,?_,?_,?_⟩
  · intro j u
    change ((join C W (e j)).filter (fun x ↦ c x = u)).card = a u
    cases e j with
    | inl y => exact (hw y.1).2 y.2 u
    | inr t => exact C.quota t u
  · intro x
    exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).trans (join_freq C W hw hf x)
  · intro z
    have hs := join_rank C W (P z) (D z) hf (fun i ↦ hr i _ _ _ (hq i z))
    exact hs.trans_eq (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm


lemma threshold_succ {k t : ℕ} (hk : 100 ≤ k) (ht : t ≤ k) :
    threshold (k+1) t ≤ 2^(k^4) := by
  have he : threshold (k+1) t = (k+1)^((2+20*t)*100) := by
    unfold threshold
    rw [pow_mul (k+1) (2+20*t),pow_add,pow_mul,pow_two,mul_assoc]
  have hf : k*((2+20*t)*100) ≤ k^4 := by
    rw [show k^4 = k*(k^2*k) by ring]
    apply Nat.mul_le_mul_left
    have hu : 10000 ≤ k^2 := by nlinarith
    have hv := Nat.mul_le_mul_right k hu
    omega
  rw [he]
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)) _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hf

lemma enlarge {k t n : ℕ} (hk : 100 ≤ k) (ht : t ≤ k) (hn : threshold k t ≤ n) :
    ∃ K, k ≤ K ∧ threshold K t ≤ n ∧ n ≤ 2^(K^4) := by
  have he : ∃ K, k ≤ K ∧ n ≤ 2^(K^4) :=
    ⟨k+n,Nat.le_add_right _ _,(Nat.le_add_left n k).trans
      ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans Nat.lt_two_pow_self.le)⟩
  let K := Nat.find he
  have hh : k ≤ K ∧ n ≤ 2^(K^4) := Nat.find_spec he
  refine ⟨K,hh.1,?_,hh.2⟩
  by_cases hx : K = k
  · exact hx.symm ▸ hn
  · have hmin : ¬ (k ≤ K-1 ∧ n ≤ 2^((K-1)^4)) := Nat.find_min he (show K-1 < K by omega)
    have hlt : 2^((K-1)^4) < n := by omega
    have hu := threshold_succ (k := K-1) (t := t) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ K)] at hu
    exact hu.trans hlt.le

theorem projected_of (mix : MixAssertion α κ) (g : GuardAssertion α κ τ)
    (R : Rank α) (c : α → κ) (a : κ → ℕ) (n k s : ℕ) (P : τ → Projection R n)
    (hk : 100 ≤ k) (ht : 0 < Fintype.card κ) (ht' : Fintype.card κ ≤ k)
    (hn : threshold k (Fintype.card κ) ≤ n)
    (hc : ∑ u, a u = s) (hs : s ≤ n) (hd : n ≤ k*(n-s)) (ha : ∀ u, n ≤ k*a u)
    (hr : Bound R n) (hb : ∀ u, Basis R n (univ.filter (fun x ↦ c x = u))) :
    ∃ V : Fin n → Finset α,
      (∀ j u, ((V j).filter (fun x ↦ c x = u)).card = a u) ∧
      (∀ x, freq V x = a (c x)) ∧
      ∀ z, s * (P z).q ≤ ∑ j, (P z).r (V j) := by
  obtain ⟨K,hK,hn',hw⟩ := enlarge hk ht' hn
  have ha' (u : κ) := (ha u).trans (Nat.mul_le_mul_right _ hK)
  obtain ⟨h,hpos,hbound,⟨A⟩⟩ := mix R c a n K s (hk.trans hK) ht (ht'.trans hK)
    hn' hc hs (hd.trans (Nat.mul_le_mul_right _ hK)) ha' hr hb
  have p : Size n K h := ⟨hk.trans hK,hpos,
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hbound) _).trans hn'⟩
  obtain ⟨E,I,⟨B⟩⟩ := flow p A (ht'.trans hK) (fun u ↦ (hb u).size)
  letI := I
  obtain ⟨C⟩ := crossing p hr ha' B
  exact realize_join g C P p hw ha'

end Rota.Dense
