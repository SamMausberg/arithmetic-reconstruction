import Arithmetic.Bases.FinalRow.RotaFieldExpand

/-!
# Alternating while holding one label per exceptional row fixed

Alternation of the determinant expansion factors into two single-basis
alternations. After removing the two nonzero determinants, each factor
is a determinant with four coordinate rows and one projector row.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5.Expansion

variable {K : Type*} [Field K] {α : Type*}

def altSum (s a : Idx) (f : Perm → K) : K :=
  ∑ p : Perm, if p s = a then ((Equiv.Perm.sign p : ℤ) : K) * f p else 0

def altern (s a t b : Idx) (f : Perm → Perm → K) : K :=
  altSum s a (fun u ↦ altSum t b (f u))

theorem alt_zero (s a : Idx) : altSum s a (fun _ ↦ (0 : K)) = 0 := by simp [altSum]

theorem alt_add (s a : Idx) (f g : Perm → K) :
    altSum s a (fun u ↦ f u + g u) = altSum s a f + altSum s a g := by
  rw [altSum, altSum, altSum, ← sum_add_distrib]
  exact sum_congr rfl (fun u _ ↦ by split <;> simp [mul_add])

theorem alt_mul_left (s a : Idx) (k : K) (f : Perm → K) :
    altSum s a (fun u ↦ k * f u) = k * altSum s a f := by
  rw [altSum, altSum, mul_sum]
  apply sum_congr rfl
  intro u _
  split <;> ring

theorem alt_mul_right (s a : Idx) (k : K) (f : Perm → K) :
    altSum s a (fun u ↦ f u * k) = altSum s a f * k := by
  rw [altSum, altSum, sum_mul]
  apply sum_congr rfl
  intro u _
  split <;> ring

theorem altern_zero (s a t b : Idx) {f : Perm → Perm → K}
    (h : ∀ u v, f u v = 0) : altern s a t b f = 0 := by
  rw [show f = fun _ _ ↦ 0 from funext (fun u ↦ funext (h u))]
  simp only [altern, alt_zero]

theorem altern_sumL (s a t b : Idx) (l : List α) (f : α → Perm → Perm → K) :
    altern s a t b (fun u v ↦ sumL l (fun x ↦ f x u v)) =
      sumL l (fun x ↦ altern s a t b (f x)) := by
  induction l with
  | nil => simp only [sumL_nil, altern, alt_zero]
  | cons x l ih =>
    simp only [sumL_cons, altern, alt_add] at ih ⊢
    rw [ih]

theorem altern_raw (p q h : Word) (w : Choices) (X Y : Mat K) (s a t b : Idx) :
    altern s a t b (raw p q h w X Y) =
      (coef p q h w : K) * alt X s a (fstWord w) * alt Y t b (sndWord w) := by
  unfold altern raw
  simp only [alt_mul_left, alt_mul_right]
  rfl

def contribution (p q h : Word) (s t : Idx) (w : Choices) (A B : Mat K) :=
  (coef p q h w : K) * (rowProj A s (fstWord w)).det * (rowProj B t (sndWord w)).det

def form (p q : Word) (s t : Idx) (A B : Mat K) :=
  sumL (admissible p q) (fun h ↦ sumL (assignments p q h)
    (fun w ↦ contribution p q h s t w A B))

theorem alt_sub (X : Mat K) (hx : X.det ≠ 0) (s a : Idx) (r : Perm) (w : Word) :
    alt (X.submatrix r id) s a w =
      (rowProj (((Frame.ofMatrix X hx).proj a).submatrix r r) s w).det *
        ((Equiv.Perm.sign r : ℤ) : K) * X.det :=
  alt_perm X hx s a w r

theorem sign_sq (r : Perm) : ((Equiv.Perm.sign r : ℤ) : K) ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign r) with h | h <;> simp [h]

theorem contribution_eq (p q h : Word) (w : Choices) {X Y : Mat K}
    (hx : X.det ≠ 0) (hy : Y.det ≠ 0) (s a t b : Idx) (r : Perm) :
    altern s a t b (raw p q h w (X.submatrix r id) (Y.submatrix r id)) =
    contribution p q h s t w (((Frame.ofMatrix X hx).proj a).submatrix r r)
      (((Frame.ofMatrix Y hy).proj b).submatrix r r) * (X.det * Y.det) := by
  rw [altern_raw, alt_sub X hx, alt_sub Y hy, contribution]
  generalize (rowProj (K := K) _ s _).det = U
  generalize (rowProj (K := K) _ t _).det = V
  linear_combination (coef p q h w : K) * U * V * X.det * Y.det * sign_sq (K := K) r

theorem form_zero {X Y : Mat K} (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (hn : ¬ Prefix 1 1 X Y) (p q : Perm) (s a t b : Idx) (r : Perm) :
    form p q s t (((Frame.ofMatrix X hx).proj a).submatrix r r)
      (((Frame.ofMatrix Y hy).proj b).submatrix r r) = 0 := by
  have hz := altern_zero s a t b (f := fun u v ↦
    (trial 1 1 (X.submatrix r id) (Y.submatrix r id) p q u v).det)
    (fun u v ↦ failed_relabel hn p q u v r)
  simp_rw [det_expand, altern_sumL, contribution_eq _ _ _ _ hx hy, sumL_mul_right] at hz
  exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero hx hy)

end Rota.Field5.Expansion
