import Arithmetic.Bases.Triangles.RotaTriangleDef
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A simultaneous permutation estimate

Choose a bijection minimizing a potential over a family of zero-one matrices.
Summing its drift under all transpositions bounds the sum of squared deviations
from the expected number of selected ones. The linear correction in the
potential makes this argument work even if some matrices are empty.
-/

noncomputable section
namespace Rota.Triangle.Index
open scoped Classical
open Set

variable {Γ : Type*} [Fintype Γ] {n d K : ℕ}

def bit (P : Prop) : ℤ := if P then 1 else 0

lemma count {α : Type*} [Fintype α] (P : α → Prop) :
    (∑ x, bit (P x)) = ({x | P x}.ncard : ℤ) := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp [bit]

variable (Q : Γ → Fin n → Prop)

def X (e : Γ ≃ Fin n) : ℤ := ∑ u, bit (Q u (e u))

def total : ℤ := ∑ u, ∑ v, bit (Q u v)

lemma X_count (e : Γ ≃ Fin n) :
    X Q e = ({u | Q u (e u)}.ncard : ℤ) := count _

lemma total_le (hn : Fintype.card Γ = n) (hq : ∀ u, {v | Q u v}.ncard ≤ d) :
    total Q ≤ (n : ℤ) * d := by
  calc
    _ ≤ ∑ _ : Γ, (d : ℤ) := by
      apply Finset.sum_le_sum
      intro u _
      rw [count]
      exact_mod_cast hq u
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]

def switched (p : Γ × Γ) : (Γ ≃ Fin n) ≃ (Γ ≃ Fin n) where
  toFun e := (Equiv.swap p.1 p.2).trans e
  invFun e := (Equiv.swap p.1 p.2).trans e
  left_inv e := by ext u; simp
  right_inv e := by ext u; simp

def delta (e : Γ ≃ Fin n) (p : Γ × Γ) := X Q (switched p e) - X Q e

lemma delta_eq (e : Γ ≃ Fin n) (u v : Γ) :
    delta Q e (u,v) =
      bit (Q u (e v)) + bit (Q v (e u)) - bit (Q u (e u)) - bit (Q v (e v)) := by
  let z (i j : Γ) := bit (Q i (e j))
  have h (t : Γ) :
      z t (Equiv.swap u v t) - z t t =
      (if u = t then z u v - z u u else 0) + (if v = t then z v u - z v v else 0) := by
    by_cases hu : t = u
    · subst t
      by_cases huv : v = u <;> simp [huv]
    by_cases hv : t = v
    · subst t
      simp [Ne.symm hu]
    simp [Ne.symm hu, Ne.symm hv, Equiv.swap_apply_of_ne_of_ne hu hv]
  unfold delta X
  rw [← Finset.sum_sub_distrib]
  change (∑ t, (z t (Equiv.swap u v t) - z t t)) = _
  simp only [h, Finset.sum_add_distrib, Fintype.sum_ite_eq]
  unfold z
  ring

lemma cross (e : Γ ≃ Fin n) : (∑ u, ∑ v, bit (Q u (e v))) = total Q :=
  Finset.sum_congr rfl (fun u _ => e.sum_comp (fun v => bit (Q u v)))

lemma diagonal (hn : Fintype.card Γ = n) (e : Γ ≃ Fin n) :
    (∑ u, ∑ _ : Γ, bit (Q u (e u))) = (n : ℤ) * X Q e := by
  simp only [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul, X, Finset.mul_sum]

lemma drift (hn : Fintype.card Γ = n) (e : Γ ≃ Fin n) :
    (∑ p, delta Q e p) = 2 * (total Q - n * X Q e) := by
  rw [Fintype.sum_prod_type]
  simp only [delta_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [cross, Finset.sum_comm (f := fun u v => bit (Q v (e u))), cross, diagonal Q hn]
  rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
  change _ + _ - _ - (n : ℤ) * X Q e = _
  ring

private lemma bit_delta (a b c d : Prop) :
    (bit a + bit b - bit c - bit d)^2 ≤ 2 * (bit a + bit b + bit c + bit d) := by
  unfold bit
  split_ifs <;> decide

lemma drift_sq (hn : Fintype.card Γ = n) (e : Γ ≃ Fin n) :
    (∑ p, delta Q e p ^ 2) ≤ 4 * (total Q + n * X Q e) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ u, ∑ v, 2 * (bit (Q u (e v)) + bit (Q v (e u)) +
        bit (Q u (e u)) + bit (Q v (e v))) := by
      refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
      rw [delta_eq]
      exact bit_delta _ _ _ _
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [cross, Finset.sum_comm (f := fun u v => bit (Q v (e u))), cross, diagonal Q hn]
      rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
      change 2 * (_ + _ + _ + (n : ℤ) * X Q e) = _
      ring


def potential (e : Γ ≃ Fin n) : ℤ :=
  n * X Q e ^ 2 + 2 * (n - total Q) * X Q e

def discrepancy (e : Γ ≃ Fin n) : ℤ := n * X Q e - total Q

lemma potential_drift (hn : Fintype.card Γ = n) (e : Γ ≃ Fin n) :
    (∑ p, (potential Q (switched p e) - potential Q e)) ≤
      8 * n * total Q - 4 * discrepancy Q e ^ 2 := by
  have hp (p : Γ × Γ) :
      potential Q (switched p e) - potential Q e =
      n * delta Q e p ^ 2 + 2 * (n * X Q e + n - total Q) * delta Q e p := by
    unfold potential delta
    ring
  simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum, drift Q hn]
  calc
    _ ≤ n * (4 * (total Q + n * X Q e)) +
        2 * (n * X Q e + n - total Q) * (2 * (total Q - n * X Q e)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (drift_sq Q hn e) (by positivity)) le_rfl
    _ = _ := by unfold discrepancy; ring

variable {ι : Type*} [Fintype ι]

lemma minimize (hn : Fintype.card Γ = n) (A : ι → Γ → Fin n → Prop) :
    ∃ e : Γ ≃ Fin n, (∑ i, discrepancy (A i) e ^ 2) ≤ 2 * n * ∑ i, total (A i) := by
  let P (e : Γ ≃ Fin n) := ∑ i, potential (A i) e
  have he : (Finset.univ : Finset (Γ ≃ Fin n)).Nonempty :=
    ⟨Fintype.equivFinOfCardEq hn, Finset.mem_univ _⟩
  obtain ⟨e, -, hmin⟩ := Finset.exists_min_image _ P he
  refine ⟨e, ?_⟩
  have h0 : 0 ≤ ∑ p, (P (switched p e) - P e) :=
    Finset.sum_nonneg (fun _ _ => sub_nonneg.mpr (hmin _ (Finset.mem_univ _)))
  unfold P at h0
  simp only [← Finset.sum_sub_distrib] at h0
  rw [Finset.sum_comm] at h0
  have h1 := h0.trans (Finset.sum_le_sum (fun i _ => potential_drift (A i) hn e))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  linarith


private lemma load_aux {N D B H Y : ℤ} (hn : 0 < N) (hd : 0 ≤ D) (hb : 0 < B)
    (hlo : 1200*B ≤ N) (hgap : 100*N*D ≤ B^2) (ha : H ≤ N*D)
    (hvar : (N*Y - H)^2 ≤ 4*N^3*D) : Y + 2*D ≤ B := by
  have hs : 6*D ≤ B := by
    apply le_of_mul_le_mul_left _ hb
    nlinarith [mul_le_mul_of_nonneg_right hlo hd]
  have hs' : (2*(N*Y-H))^2 ≤ (N*B)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hgap (sq_nonneg N), show 0 ≤ N^3*D by positivity]
  have hy : 2*(N*Y-H) ≤ N*B := by nlinarith [show 0 ≤ N*B by positivity]
  apply le_of_mul_le_mul_left _ hn
  nlinarith [mul_le_mul_of_nonneg_left hs hn.le]

/-- One indexing keeps the diagonal small in every matrix at once. -/
theorem simultaneous (A : ι → Γ → Fin n → Prop)
    (hn : Fintype.card Γ = n) (hi : Fintype.card ι ≤ 2*n)
    (ha : ∀ i u, {v | A i u v}.ncard ≤ d)
    (hk : 100 ≤ K) (hlo : 1200*K ≤ n) (hgap : 100*n*d ≤ K^2) :
    ∃ e : Γ ≃ Fin n, ∀ i, {u | A i u (e u)}.ncard + 2*d ≤ K := by
  obtain ⟨e, he⟩ := minimize hn A
  have htot : (∑ i, total (A i)) ≤ 2 * (n : ℤ)^2 * d := by
    calc
      _ ≤ ∑ _ : ι, (n : ℤ) * d :=
        Finset.sum_le_sum (fun i _ => total_le (A i) hn (ha i))
      _ = (Fintype.card ι : ℤ) * (n * d) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 2 * (n : ℤ) * (n * d) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
      _ = _ := by ring
  refine ⟨e, fun i => ?_⟩
  have hvar : discrepancy (A i) e ^ 2 ≤ 4 * (n : ℤ)^3 * d := by
    calc
      _ ≤ ∑ j, discrepancy (A j) e ^ 2 :=
        Finset.single_le_sum (f := fun j => discrepancy (A j) e ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ 2 * n * ∑ j, total (A j) := he
      _ ≤ 2 * n * (2 * (n : ℤ)^2 * d) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
      _ = _ := by ring
  have hfin := load_aux (N := n) (D := d) (B := K) (H := total (A i)) (Y := X (A i) e)
    (by omega) (by omega) (by omega) (by exact_mod_cast hlo) (by exact_mod_cast hgap)
    (total_le (A i) hn (ha i)) hvar
  rw [X_count] at hfin
  exact_mod_cast hfin

end Rota.Triangle.Index
