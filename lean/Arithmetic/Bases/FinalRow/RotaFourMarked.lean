import Arithmetic.Bases.FinalRow.RotaFourProject

/-!
# Expanding the marked alternation into projector entries
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field4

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


theorem altern_raw (z : Signed) (X Y : Mat K) (s a t b : Idx) :
    altern s a t b (raw z X Y) =
      (z.2 : K) * alt X s a z.1.1 * alt Y t b z.1.2 := by
  unfold altern raw
  simp only [alt_mul_left, alt_mul_right]
  rfl

structure Atom where
  factor : ℤ
  i : Idx
  j : Idx
  k : Idx
  l : Idx
  deriving DecidableEq, Repr

def missingSign (s : Idx) (w : Word) (j : Idx) : ℤ :=
  wordSign (Function.update w s j)

def missing (s : Idx) (w : Word) : List Idx :=
  letters.filter (fun j ↦ decide (missingSign s w j ≠ 0))

def atom (s : Idx) (z : Signed) (j l : Idx) : Atom :=
  ⟨z.2 * missingSign s z.1.1 j * missingSign s z.1.2 l, z.1.1 s, j, z.1.2 s, l⟩

def atomsAt (s : Idx) (z : Signed) : List Atom :=
  (missing s z.1.1).flatMap fun j ↦
    (missing s z.1.2).map fun l ↦ atom s z j l

def atoms (s : Idx) : List Atom := terms.flatMap (atomsAt s)

def Atom.value (A B : Mat K) (u : Atom) := (u.factor : K) * A u.i u.j * B u.k u.l

theorem rowProj_sparse (A : Mat K) (s : Idx) (w : Word) :
    (rowProj A s w).det = sumL (missing s w) (fun j ↦ (missingSign s w j : K) * A (w s) j) := by
  rw [missing, sumL_filter, sumL_letters, rowProj_det]
  · rfl
  intro j hj
  have he : missingSign s w j = 0 := by simpa using hj
  rw [he, Int.cast_zero, zero_mul]


theorem atom_sum (s : Idx) (z : Signed) (A B : Mat K) :
    sumL (atomsAt s z) (Atom.value A B) =
      (z.2 : K) * (rowProj A s z.1.1).det * (rowProj B s z.1.2).det := by
  rw [rowProj_sparse, rowProj_sparse, atomsAt, sumL_flat,
    ← sumL_mul_left (missing s z.1.1), ← sumL_mul_right]
  apply sumL_congr
  intro j
  rw [sumL_map, ← sumL_mul_left]
  apply sumL_congr
  intro l
  simp only [Atom.value, atom, Int.cast_mul]
  ring

theorem contribution_eq (z : Signed) {X Y : Mat K}
    (hx : X.det ≠ 0) (hy : Y.det ≠ 0) (s a b : Idx) :
    altern s a s b (raw z X Y) =
    sumL (atomsAt s z)
      (Atom.value ((Frame.ofMatrix X hx).proj a) ((Frame.ofMatrix Y hy).proj b)) *
      (X.det * Y.det) := by
  rw [altern_raw, alt_eq X hx, alt_eq Y hy, atom_sum]
  ring

theorem atoms_zero {X Y : Mat K} (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (hn : ¬ Prefix 1 X Y) (s a b : Idx) :
    sumL (atoms s) (Atom.value ((Frame.ofMatrix X hx).proj a) ((Frame.ofMatrix Y hy).proj b)) = 0 := by
  have hz := altern_zero s a s b (f := fun u v ↦ (trial 1 X Y 1 u v).det)
    (fun u v ↦ by_contra (fun h ↦ hn ⟨1, u, v, h⟩))
  simp_rw [det_expand, altern_sumL, contribution_eq _ hx hy, sumL_mul_right] at hz
  rw [atoms, sumL_flat]
  exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero hx hy)

def omitSlot (s : Idx) (f : Idx → K) := (∑ i, f i) - f s

def mixed (A B : Mat K) (s : Idx) :=
  omitSlot s (fun i ↦ omitSlot s (fun j ↦ A i i * B j j - A i j * B j i))

end Rota.Field4
