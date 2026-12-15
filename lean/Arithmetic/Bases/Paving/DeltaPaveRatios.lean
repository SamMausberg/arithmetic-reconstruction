import Arithmetic.Bases.Paving.DeltaPaveLevels

/-! Factorial estimates and a finite union bound for the three movable rows. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

namespace Ratios

variable {m k : ℕ}

lemma first_choose (hm : 4 ≤ m) : 3 * (m+2).choose 3 ≤ m^3 := by
  have h : (m+2).choose 2 ≤ m^2 := by
    have ht := Nat.choose_succ_right_eq (m+2) 1
    rw [Nat.choose_one_right,show m+2-1 = m+1 by omega] at ht
    nlinarith
  rw [mul_comm,show 3 = 2+1 from rfl,Nat.choose_succ_right_eq,
    show m+2-2 = m by omega,pow_succ]
  exact Nat.mul_le_mul_right _ h

lemma large_factorial (hm : 4 ≤ m) : m*(m+2) ≤ m.factorial := by
  have hh := Nat.factorial_le (show 2 ≤ m-2 by omega)
  rw [Nat.factorial_two] at hh
  have h₁ : m+2 ≤ (m-1).factorial := by
    rw [← Nat.mul_factorial_pred (by omega : m-1 ≠ 0)]
    exact (show m+2 ≤ (m-1)*2 by omega).trans (Nat.mul_le_mul_left _ hh)
  exact (Nat.mul_le_mul_left _ h₁).trans_eq (Nat.mul_factorial_pred (by omega))

lemma last (hm : 4 ≤ m) : 4*m < m.factorial := by
  have hh := Nat.mul_lt_mul_of_pos_right (by omega : 4 < m+2) (by omega : 0 < m)
  rw [mul_comm (m+2)] at hh
  exact hh.trans_le (large_factorial hm)

lemma second_last (hm : 4 ≤ m) : 4*((m+2) * m.choose 2) ≤ m.factorial^2 := by
  have hh : m.choose 2 ≤ m^2 := by
    rw [Nat.choose_two_right,pow_two]
    have := Nat.mul_le_mul_left m (show m-1 ≤ m by omega)
    omega
  calc
    _ ≤ (m+2)*((m+2) * m^2) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hh)
    _ = (m*(m+2))^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (large_factorial hm) _

def cost (m k : ℕ) :=
  3^k * ((m+2).choose (k+2) * m.choose (k-1) * ((m-k).factorial^3))

lemma first (hm : 4 ≤ m) : cost m 1 ≤ m.factorial^3 := by
  unfold cost
  rw [show 1-1 = 0 from rfl,Nat.choose_zero_right,mul_one,pow_one,← mul_assoc]
  refine (Nat.mul_le_mul_right _ (first_choose hm)).trans_eq ?_
  rw [← mul_pow,Nat.mul_factorial_pred (by omega)]

lemma step (hk : 1 ≤ k) (hm : k+3 ≤ m) : cost m (k+1) ≤ cost m k := by
  let r := m-k
  have hr : 3 ≤ r := by unfold r; omega
  have ha : (m+2).choose (k+1+2) * (k+3) = (m+2).choose (k+2) * r := by
    rw [show k+1+2 = k+2+1 by omega,show k+3 = k+2+1 by omega,
      Nat.choose_succ_right_eq,show m+2-(k+2) = r by unfold r; omega]
  have hb : m.choose (k+1-1) * k = m.choose (k-1) * (r+1) := by
    have ht := Nat.choose_succ_right_eq m (k-1)
    rwa [show k-1+1 = k by omega,show m-(k-1) = r+1 by unfold r; omega,
      ← show k+1-1 = k by omega] at ht
  have hf : r * (m-(k+1)).factorial = (m-k).factorial :=
    Nat.mul_factorial_pred (by omega : m-k ≠ 0)
  have hi : 3*r*(r+1) ≤ ((k+3)*k)*r^3 := by
    have hh : 3*(r+1) ≤ 4*r^2 := by nlinarith
    calc
      3*r*(r+1) = 3*(r+1)*r := by ring
      _ ≤ 4*r^2*r := Nat.mul_le_mul_right _ hh
      _ = 4*r^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
  let c := 3^k * (m+2).choose (k+2) * m.choose (k-1) * ((m-(k+1)).factorial^3)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (k+3)*k)
  calc
    (k+3)*k * cost m (k+1) =
        3^k * ((m+2).choose (k+1+2) * (k+3)) * (m.choose (k+1-1) * k) *
          ((m-(k+1)).factorial^3) * 3 := by unfold cost; ring
    _ = 3*r*(r+1)*c := by rw [ha,hb]; unfold c; ring
    _ ≤ ((k+3)*k)*r^3*c := Nat.mul_le_mul_right _ hi
    _ = (k+3)*k * cost m k := by unfold cost c; rw [← hf]; ring

lemma middle (hm : 4 ≤ m) (hk : 1 ≤ k) (hu : k ≤ m-2) :
    cost m k ≤ m.factorial^3 := by
  induction k, hk using Nat.le_induction with
  | base => exact first hm
  | succ k hk ih => exact (step hk (by omega)).trans (ih (by omega))

end Ratios

lemma ratio_reduce {q x y a b : ℕ} (ha : 0 < a)
    (h : a * x ≤ b * y) (ht : q*b ≤ a) : q*x ≤ y := by
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    a * (q*x) = q * (a*x) := by ring
    _ ≤ q * (b*y) := Nat.mul_le_mul_left _ h
    _ = q*b*y := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ht

lemma bands {τ : Type*} [Fintype τ] (Ω : Set τ) (E : ℕ → Set τ) {m : ℕ}
    (hΩ : 0 < Ω.ncard)
    (h : ∀ k, 1 ≤ k → k ≤ m-2 → 3^k * (E k).ncard ≤ Ω.ncard)
    (h₁ : 4 * (E (m-1)).ncard ≤ Ω.ncard) (h₂ : 4 * (E m).ncard ≤ Ω.ncard) :
    ∃ A ∈ Ω, ∀ k, 1 ≤ k → k ≤ m → A ∉ E k := by
  let T (k : ℕ) := {A | ∃ j, 1 ≤ j ∧ j ≤ k ∧ A ∈ E j}
  have hh (k : ℕ) (hk : k ≤ m-2) :
      2 * 3^k * (T k).ncard + Ω.ncard ≤ 3^k * Ω.ncard := by
    induction k with
    | zero =>
      have he : T 0 = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro A ⟨j,hj,h₀,_⟩
        omega
      simp [he]
    | succ k ih =>
      have hs : T (k+1) ⊆ T k ∪ E (k+1) := by
        rintro A ⟨j,hj,hk',hA⟩
        rcases Nat.eq_or_lt_of_le hk' with rfl|hl
        · exact .inr hA
        exact .inl ⟨j,hj,by omega,hA⟩
      have hc := (ncard_le_ncard hs).trans (ncard_union_le _ _)
      have hh' := ih (by omega)
      have ht := h (k+1) (by omega) hk
      calc
        _ ≤ 2 * 3^(k+1) * ((T k).ncard + (E (k+1)).ncard) + Ω.ncard :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _
        _ = 3 * (2 * 3^k * (T k).ncard) + 2 * (3^(k+1) * (E (k+1)).ncard) +
              Ω.ncard := by ring
        _ ≤ 3 * (3^k * Ω.ncard) := by omega
        _ = _ := by ring
  have ht : 2 * (T (m-2)).ncard < Ω.ncard := by
    have hb := hh (m-2) le_rfl
    by_contra! hn
    have hc := Nat.mul_le_mul_left (3^(m-2)) hn
    rw [← mul_assoc,mul_comm (3^(m-2)) 2] at hc
    omega
  by_contra! hb
  have hs : Ω ⊆ T (m-2) ∪ E (m-1) ∪ E m := by
    intro A hA
    obtain ⟨k,hk,hu,he⟩ := hb A hA
    by_cases he' : k = m
    · exact .inr (he' ▸ he)
    by_cases he'' : k = m-1
    · exact .inl (.inr (he'' ▸ he))
    exact .inl (.inl ⟨k,hk,by omega,he⟩)
  have := ncard_le_ncard hs
  have := ncard_union_le (T (m-2)) (E (m-1))
  have := ncard_union_le (T (m-2) ∪ E (m-1)) (E m)
  omega

end Rota.Delta.Pave
