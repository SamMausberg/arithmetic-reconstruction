import Arithmetic.Bases.RepeatedPoints.RotaFullFrameCompare

/-! Summing over pairs of columns and bounding each palette load. -/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Balance

variable {γ ι π : Type*} {b : ℕ}

lemma sum_compare (f : Fin b → Fin b → ℕ)
    (h : ∀ c d, f c c + f d d ≤ 2 * (f c d + f d c)) :
    b * ∑ c, f c c ≤ 2 * ∑ c, ∑ d, f c d := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦
    Finset.sum_le_sum (s := Finset.univ) (fun d _ ↦ h c d))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at hh
  rw [Finset.sum_comm (f := fun d c ↦ f c d)] at hh
  omega

def mass [Fintype ι] (T : ι → Set γ) (Q : Set γ) : ℕ :=
  ∑ i, (Q ∩ T i).ncard

variable [Fintype ι] [Fintype γ] [Fintype π]
  {T : ι → Set γ} {Q : π → Set γ} {m : π → ℕ} {Z : ι → Fin b → γ}

lemma Proper.total (h : Proper T Z) (A : Set γ) :
    ∑ c, (A ∩ strip Z c).ncard = mass T A := by
  have h₁ (c : Fin b) : (A ∩ strip Z c).ncard = ∑ i, flag A (Z i c) :=
    (flag_image A (h.cols c)).symm
  simp_rw [h₁]
  rw [Finset.sum_comm,mass]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (h.rows i).2,flag_image A (h.rows i).1]

lemma Proper.sum_load (h : Proper T Z) (Q : π → Set γ) (m : π → ℕ) (c : Fin b) :
    ∑ d, load b Q m (strip Z c) (strip Z d) =
      ∑ i, power b (m i) (Q i) (strip Z c) * mass T (Q i) := by
  unfold load
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,h.total]

lemma Best.total (h : Best Q m T Z) :
    b * ∑ c, ∑ i, power b (m i) (Q i) (strip Z c) * (Q i ∩ strip Z c).ncard ≤
    2 * ∑ c, ∑ i, power b (m i) (Q i) (strip Z c) * mass T (Q i) := by
  have hh := sum_compare (fun c d ↦ load b Q m (strip Z c) (strip Z d)) h.load_pair
  simp_rw [h.sum_load] at hh
  exact hh

def extra (b m a : ℕ) := if m ≤ a then b * 2^(b-m+a) else 0

lemma individual {m a t : ℕ} (hm : m ≤ b) (ht : 2*t + b ≤ b*m) :
    2 * (2^(b-m+a) * t) + extra b m a ≤
      b * (2^(b-m+a) * a) + 2^b * b^2 := by
  unfold extra
  by_cases ha : m ≤ a
  · rw [if_pos ha]
    calc
      _ = 2^(b-m+a) * (2*t+b) := by ring
      _ ≤ 2^(b-m+a) * (b*a) :=
        Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left b ha))
      _ = b * (2^(b-m+a) * a) := by ring
      _ ≤ _ := Nat.le_add_right _ _
  rw [if_neg ha,add_zero]
  calc
    _ = 2^(b-m+a) * (2*t) := by ring
    _ ≤ 2^b * b^2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (by rw [sq]; exact (Nat.le_add_right _ b).trans (ht.trans (Nat.mul_le_mul_left _ hm)))
    _ ≤ _ := Nat.le_add_left _ _

lemma Best.extra_sum (h : Best Q m T Z)
    (hm : ∀ i, m i ≤ b) (ht : ∀ i, 2*mass T (Q i) + b ≤ b*m i) :
    ∑ c, ∑ i, extra b (m i) (Q i ∩ strip Z c).ncard ≤
      b * (Fintype.card π * (2^b * b^2)) := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
      individual (a := (Q i ∩ strip Z c).ncard) (hm i) (ht i)))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at h₁
  have h₂ := h.total
  unfold power at h₂
  rw [show b * (Fintype.card π * (2^b * b^2)) =
    2^b * (Fintype.card π * (b * b^2)) by ring]
  omega

theorem Best.small (h : Best Q m T Z)
    (hm : ∀ i, m i ≤ b) (ht : ∀ i, 2*mass T (Q i) + b ≤ b*m i)
    (hl : ∀ i, Fintype.card π * b^2 < 2^(m i)) (i : π) (c : Fin b) :
    (Q i ∩ strip Z c).ncard < 2*m i := by
  have h₁ := h.extra_sum hm ht
  let a := (Q i ∩ strip Z c).ncard
  have h₂ : extra b (m i) a ≤ b * (Fintype.card π * (2^b * b^2)) := by
    refine le_trans ?_ h₁
    refine le_trans ?_ (Finset.single_le_sum (f := fun c ↦
      ∑ i, extra b (m i) (Q i ∩ strip Z c).ncard) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ c))
    exact Finset.single_le_sum (f := fun i ↦ extra b (m i) (Q i ∩ strip Z c).ncard)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  change a < 2*m i
  by_contra! ha
  rw [extra,if_pos (by omega)] at h₂
  have h₃ := Nat.le_of_mul_le_mul_left h₂ (Nat.zero_lt_of_lt c.isLt)
  apply (hl i).not_ge
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
  calc
    _ = 2^(b+m i) := (pow_add _ _ _).symm
    _ ≤ 2^(b-m i+a) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := h₃.trans_eq (by ring)

end Rota.Full.Balance
