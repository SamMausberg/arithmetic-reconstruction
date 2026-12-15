import Arithmetic.Bases.Types.RotaSageBarycentric
import Arithmetic.Bases.Types.RotaDenseTemplate
import Arithmetic.Bases.Types.RotaSageRound

/-!
# Weighted union of template families

For every vertex of the nearby simplex we use one template family. The
families need not have the same cardinality. Giving each member its
family's weight divided by its size makes each point total exact.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

variable {α κ : Type*} [DecidableEq α] [Fintype κ] [DecidableEq κ]

structure Weighted (R : Rank α) (c : α → κ) (a : κ → ℕ) (n k s h : ℕ) where
  M : Fin h → Finset α
  w : Fin h → ℝ
  base : ∀ i, Basis R n (M i)
  mass : ∑ i, w i = (s : ℝ)
  nonneg : ∀ i, 0 ≤ w i
  lower : ∀ i, (s : ℝ) ≤ 2*k*h*w i
  exact_w : ∀ x, ∑ i, (if x ∈ M i then w i else 0) = (a (c x) : ℝ)
  quota : ∀ i u, k^18 * Nat.dist (s * load c (M i) u) (n * a u) ≤ s*n

private lemma scaled_quota {k t n s m a z D : ℕ} (hk : 100 ≤ k) (ht : t ≤ k)
    (hn : k^20 ≤ n) (hD : D < 2*t)
    (hq : Nat.dist (k^20 * m) (n*z) ≤ k^20*t)
    (hz : Nat.dist (s*z) (k^20 * a) ≤ s*D) :
    k^18 * Nat.dist (s*m) (n*a) ≤ s*n := by
  have H₁ := Nat.mul_le_mul_left s hq
  have H₂ := Nat.mul_le_mul_left n hz
  rw [←Nat.dist_mul_left,mul_left_comm s (k^20),mul_left_comm s n] at H₁
  rw [←Nat.dist_mul_left,mul_left_comm n (k^20)] at H₂
  have h := (Nat.dist.triangle_inequality _ _ _).trans (Nat.add_le_add H₁ H₂)
  rw [Nat.dist_mul_left] at h
  have h' : k^20 * Nat.dist (s*m) (n*a) ≤ k^2 * (s*n) := by
    calc
      _ ≤ s*(k^20*t) + n*(s*D) := h
      _ ≤ s*(n*k) + n*(s*(2*k)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hn ht))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hD.le.trans (by omega))))
      _ = (3*k) * (s*n) := by ring
      _ ≤ k^2 * (s*n) := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
  rw [show k^20 = k^2 * k^18 from by ring,mul_assoc] at h'
  exact Nat.le_of_mul_le_mul_left h' (Nat.pow_pos (by omega))

omit [Fintype κ] [DecidableEq κ] in
private lemma family_weight {S H z r D : ℕ} (U : Fin H → Finset α) (x : α)
    (hH : 0 < H) (hf : S * freq U x = H*z) :
    (S : ℝ) * (∑ i, if x ∈ U i then (r : ℝ)/D/H else 0) = (r : ℝ)*z/D := by
  have hH' : (H : ℝ) ≠ 0 := by positivity
  have h (i) : (if x ∈ U i then (r : ℝ)/D/H else 0) =
      ((if x ∈ U i then 1 else 0 : ℕ) : ℝ) * ((r : ℝ)/D/H) := by split <;> simp
  simp_rw [h]
  rw [←sum_mul,←Nat.cast_sum,←mul_assoc,←Nat.cast_mul]
  change ((S * freq U x : ℕ) : ℝ) * ((r : ℝ)/D/H) = _
  rw [hf,Nat.cast_mul,mul_comm (H : ℝ),mul_assoc,mul_div_cancel₀ _ hH',
    ←mul_div_assoc,mul_comm (z : ℝ)]

theorem weighted [Fintype α] (R : Rank α) (c : α → κ) (a : κ → ℕ)
    (n k s : ℕ) (hk : 100 ≤ k) (ht : 0 < Fintype.card κ) (ht' : Fintype.card κ ≤ k)
    (hn : k^20 ≤ n) (hs : 0 < s) (ha : ∑ u, a u = s) (hS : ∀ u, 2*s ≤ k^20*a u)
    (hr : Bound R n) (hb : ∀ u, Basis R n (univ.filter (fun x ↦ c x = u))) :
    ∃ h, 0 < h ∧ h ≤ k*(k^20)^(Fintype.card κ) ∧ Nonempty (Weighted R c a n k s h) := by
  obtain ⟨D,r,z,hz⟩ := nearby a s (k^20) hs ha hS
  have hk' : 0 < k := by omega
  have hD : 0 < D := ht.trans_le hz.lower
  have hD' : (D : ℝ) ≠ 0 := by positivity
  have hS' : 0 < k^20 := by positivity
  choose H hH hH' hU using fun j ↦ template R n c (z j) _ hr hb (hz.pos j) (hz.sum j) hS'
  choose U hu using hU
  let I := Σ j, Fin (H j)
  let h := ∑ j, H j
  let e : Fin h ≃ I := Fintype.equivOfCardEq (by simp [I,Fintype.card_sigma,h])
  let w (j : κ) := (r j : ℝ)/D/(H j)
  have hle (j) : H j ≤ h := single_le_sum (f := H) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  have hpos : 0 < h := by
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp ht
    exact (hH j).trans_le (hle j)
  have hbound : h ≤ k*(k^20)^(Fintype.card κ) := by
    have hh := sum_le_sum (s := univ) (fun j _ ↦ hH' j)
    rw [sum_const,card_univ,smul_eq_mul] at hh
    exact hh.trans (Nat.mul_le_mul_right _ ht')
  refine ⟨h,hpos,hbound,⟨⟨fun i ↦ U (e i).1 (e i).2,fun i ↦ w (e i).1,
    fun i ↦ (hu _).base _,?_,?_,?_,?_,?_⟩⟩⟩
  · rw [Fintype.sum_equiv e _ (fun i ↦ w i.1) (fun _ ↦ rfl),Fintype.sum_sigma]
    have hh (j) : (∑ _ : Fin (H j), w j) = (r j : ℝ)/D := by
      have hj : (H j : ℝ) ≠ 0 := by have := hH j; positivity
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_div_cancel₀ _ hj
    simp only [hh,div_eq_mul_inv,←sum_mul,←Nat.cast_sum,hz.total,Nat.cast_mul]
    rw [mul_assoc,mul_inv_cancel₀ hD',mul_one]
  · intro i
    unfold w
    positivity
  · intro i
    let j := (e i).1
    have hj : (H j : ℝ) ≠ 0 := by have := hH j; positivity
    have hlow : (s : ℝ) ≤ r j := by exact_mod_cast (hz.range j).1
    have hdj : D * H j ≤ 2*k*h :=
      Nat.mul_le_mul (hz.upper.le.trans (by omega)) (hle j)
    have hdj' : (D : ℝ) * H j ≤ 2*k*h := by exact_mod_cast hdj
    have he : (r j : ℝ) = (D : ℝ) * H j * w j := by
      unfold w
      rw [mul_assoc,mul_div_cancel₀ _ hj,mul_div_cancel₀ _ hD']
    exact hlow.trans (he.le.trans (mul_le_mul_of_nonneg_right hdj' (by unfold w; positivity)))
  · intro x
    rw [Fintype.sum_equiv e _ (fun i ↦ if x ∈ U i.1 i.2 then w i.1 else 0)
      (fun _ ↦ rfl),Fintype.sum_sigma]
    apply mul_left_cancel₀ (show ((k^20 : ℕ) : ℝ) ≠ 0 from by positivity)
    rw [mul_sum]
    have hh (j) := family_weight (r := r j) (D := D) (U j) x (hH j) ((hu j).freq x)
    simp only [w,hh]
    simp only [div_eq_mul_inv,←sum_mul,←Nat.cast_mul,←Nat.cast_sum,hz.exact_sum]
    push_cast
    rw [mul_comm (D : ℝ),mul_assoc,mul_inv_cancel₀ hD',mul_one]
  · intro i u
    exact scaled_quota hk ht' hn hz.upper ((hu (e i).1).quota (e i).2 u) (hz.near _ u)

end Rota.Dense
