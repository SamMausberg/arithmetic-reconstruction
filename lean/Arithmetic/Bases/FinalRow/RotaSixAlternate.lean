import Arithmetic.Bases.FinalRow.RotaSixPartial

/-! Full alternation in the first basis after fixing one label
in the second. Only three diagonal coefficients survive. -/
open Matrix Finset
namespace Rota.Six

def weight (a : Decorated) : ℤ := a.2 * wordSign a.1.1
def coeff (i : I) (a : Decorated) : ℤ :=
  if a.1.2.1 = i then weight a else 0
def supported (a : Decorated) : Bool :=
  decide (weight a = 0 ∨ (a.1.2.1 = a.1.2.2 ∧
    (a.1.2.1 = 0 ∨ a.1.2.1 = 1 ∨ a.1.2.1 = 3)))
def totals (l : List Decorated) :=
  (l.all supported, (l.map (coeff 0)).sum, (l.map (coeff 1)).sum, (l.map (coeff 3)).sum)

variable {K : Type*} [Field K]

def full (f : Perm → K) := ∑ s, ((Equiv.Perm.sign s : ℤ) : K) * f s

theorem full_test (X : Mat K) (w : Word) :
    full (test X w) = (wordSign w : K) * X.det := by
  let A : Mat K := Matrix.of (fun i => coord (w i))
  have he (i j : I) : (A * X) i j = X (w i) j := by
    simp [A,Matrix.mul_apply,coord]
  rw [← det_coord_rows (K := K) w,← det_mul,← det_transpose,Matrix.det_apply']
  change _ = ∑ s : Perm, ((Equiv.Perm.sign s : ℤ) : K) * ∏ i, (A*X)ᵀ (s i) i
  simp only [full,test,transpose_apply,he]

theorem full_sum (X B : Mat K) (l : List Decorated) :
    full (fun s => sumL l (contribution X B s)) =
    sumL l (fun a => (weight a : K) * B a.1.2.1 a.1.2.2) * X.det := by
  unfold full
  simp_rw [← sumL_mul_left]
  rw [sumL_switch l (fun a s => ((Equiv.Perm.sign s : ℤ) : K) * contribution X B s a),
    ← sumL_mul_right]
  apply sumL_congr
  intro a
  have he : (∑ s, ((Equiv.Perm.sign s : ℤ) : K) * contribution X B s a) =
      full (test X a.1.1) * (a.2 : K) * B a.1.2.1 a.1.2.2 := by
    rw [full, sum_mul, sum_mul]
    apply sum_congr rfl
    intro s _
    unfold contribution value
    ring
  rw [he,full_test,weight,Int.cast_mul]
  ring

lemma terms_split (B : Mat K) (a : Decorated) (h : supported a = true) :
    (weight a : K) * B a.1.2.1 a.1.2.2 =
    (coeff 0 a : K) * B 0 0 + (coeff 1 a : K) * B 1 1 + (coeff 3 a : K) * B 3 3 := by
  rw [supported,decide_eq_true_eq] at h
  rcases h with h | ⟨he,h|h|h⟩
  · simp [h,coeff]
  all_goals simp [coeff,← he,h]

lemma cast_sum (l : List Decorated) (i : I) :
    sumL l (fun a => (coeff i a : K)) = ((l.map (coeff i)).sum : ℤ) := by
  simp [sumL, Function.comp_def]

theorem sums_read (l : List Decorated) (ht : totals l = (true,16,16,16)) (B : Mat K) :
    sumL l (fun a => (weight a : K) * B a.1.2.1 a.1.2.2) =
    16 * (B 0 0 + B 1 1 + B 3 3) := by
  simp only [totals,Prod.mk.injEq] at ht
  obtain ⟨hs,h0,h1,h3⟩ := ht
  calc
    _ = sumL l (fun a => (coeff 0 a : K) * B 0 0 +
        (coeff 1 a : K) * B 1 1 + (coeff 3 a : K) * B 3 3) := by
      apply congrArg List.sum
      exact List.map_congr_left (fun a ha => terms_split B a (List.all_eq_true.mp hs a ha))
    _ = _ := by
      simp only [sumL_add,sumL_mul_right,cast_sum,h0,h1,h3]
      push_cast
      ring

theorem diagonal_relation (h16 : (2 : K) ≠ 0) {X B : Mat K} (hx : X.det ≠ 0)
    (ht : totals atoms = (true,16,16,16)) (h : Relations X B) (e : Perm) :
    B (e 0) (e 0) + B (e 1) (e 1) + B (e 3) (e 3) = 0 := by
  have hh : full (fun s => sumL atoms (contribution (rows e X) (both e B) s)) = 0 := by
    simp [full,h e]
  rw [full_sum,sums_read _ ht] at hh
  have hn : (16 : K) ≠ 0 := by
    rw [show (16 : K) = 2^4 by norm_num]
    exact pow_ne_zero _ h16
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (rows_inv e hx))).resolve_left hn

theorem odd_impossible (h2 : (2 : K) ≠ 0) {X : Mat K} (hx : X.det ≠ 0)
    (ht : totals atoms = (true,16,16,16)) (F : Frame K) (h : Relations X (F.proj 0)) : False := by
  let e : Perm := (Equiv.swap 0 2).trans ((Equiv.swap 1 4).trans (Equiv.swap 3 5))
  have h0 : F.profile 0 0 + F.profile 0 1 + F.profile 0 3 = 0 :=
    diagonal_relation h2 hx ht h 1
  have h1 : F.profile 0 2 + F.profile 0 4 + F.profile 0 5 = 0 :=
    diagonal_relation h2 hx ht h e
  have ht' := F.trace 0
  rw [Fin.sum_univ_six] at ht'
  exact one_ne_zero (show (1 : K) = 0 by rw [← ht']; linear_combination h0 + h1)

end Rota.Six
