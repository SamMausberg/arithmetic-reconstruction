import Arithmetic.Bases.FinalRow.RotaSixExpand
import Arithmetic.Bases.FinalRow.RotaSixProject

/-! Alternation in all but one label of the second basis. -/
open Matrix Finset
namespace Rota.Six

abbrev Decorated := Atom × ℤ

def missingSign (w : Word) (j : I) : ℤ :=
  wordSign (fun i => if i = 0 then j else w i)

def missing (w : Word) := letters.filter (fun j => decide (missingSign w j ≠ 0))

def atomsAt (z : Signed) : List Decorated :=
  (missing z.1.2).map fun j => ((z.1.1,z.1.2 0,j),z.2 * missingSign z.1.2 j)

def atoms := terms.flatMap atomsAt

def code (a : Atom) := Bits.raw (Bits.word a.1) a.2.1 a.2.2
theorem code_inj : Function.Injective code := by
  rintro ⟨x,i,j⟩ ⟨y,k,l⟩ h
  obtain ⟨e,h₁,h₂⟩ : Bits.word x = Bits.word y ∧ i = k ∧ j = l := Bits.raw_inj h
  rw [Bits.word_inj e,h₁,h₂]

def signedCode (a : Decorated) := (code a.1, a.2)
theorem signedCode_inj : Function.Injective signedCode := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  obtain ⟨e,f⟩ : code x = code y ∧ i = j := Prod.mk.inj h
  rw [code_inj e,f]

noncomputable section
variable {K : Type*} [Field K]

def value (X B : Mat K) (s : Perm) (a : Atom) : K :=
  test X a.1 s * B a.2.1 a.2.2

def contribution (X B : Mat K) (s : Perm) (a : Decorated) :=
  (a.2 : K) * value X B s a.1

theorem rowProj_sparse (A : Mat K) (w : Word) :
    (rowProj A 0 w).det = sumL (missing w) (fun j ↦ (missingSign w j : K) * A (w 0) j) := by
  rw [missing, sumL_filter, sumL_letters, rowProj_det]
  · have he (j : I) : Function.update w 0 j = (fun i => if i = 0 then j else w i) := by
      funext i
      by_cases hi : i = 0
      · subst i; simp
      simp [hi]
    simp only [he,missingSign]
  intro j hj
  have he : missingSign w j = 0 := by simpa using hj
  rw [he, Int.cast_zero, zero_mul]

theorem atom_sum (z : Signed) (X B : Mat K) (s : Perm) :
    sumL (atomsAt z) (contribution X B s) =
      (z.2 : K) * test X z.1.1 s * (rowProj B 0 z.1.2).det := by
  rw [rowProj_sparse, atomsAt, sumL_map, ← sumL_mul_left]
  apply sumL_congr
  intro j
  simp only [contribution, value, Int.cast_mul]
  ring

theorem contribution_eq (z : Signed) (X Y : Mat K) (F : Frame K) (h : F.x = column Y)
    (s : Perm) (a : I) :
    altSum 0 a (raw z X Y s) = sumL (atomsAt z) (contribution X (F.proj a) s) * Y.det := by
  unfold raw
  rw [alt_mul_left,atom_sum]
  change _ * alt Y 0 a z.1.2 = _
  rw [alt_eq_frame Y F h, ← mul_assoc]

def rows (e : Perm) (X : Mat K) := X.submatrix e id
def both (e : Perm) (B : Mat K) := B.submatrix e e

lemma rows_inv {X : Mat K} (e : Perm) (hx : X.det ≠ 0) : (rows e X).det ≠ 0 := by
  rw [rows,Matrix.det_permute]
  apply mul_ne_zero _ hx
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he | he <;> simp [he]

def Failure (X Y : Mat K) := ∀ (e s t : Perm), (trial (rows e X) (rows e Y) s t).det = 0

def Relations (X B : Mat K) := ∀ (e s : Perm),
  sumL atoms (contribution (rows e X) (both e B) s) = 0

lemma Relations.reindex {X B : Mat K} (h : Relations X B) (e : Perm) :
    Relations (rows e X) (both e B) := fun r => h (r.trans e)

theorem obtain_relations {X Y : Mat K} (hy : Y.det ≠ 0) (h : Failure X Y) (a : I) :
    Relations X ((Frame.ofMatrix Y hy).proj a) := by
  intro e s
  let F := (Frame.ofMatrix Y hy).reindex e
  have he : F.x = column (rows e Y) := rfl
  have hh : altSum 0 a (fun t ↦ (trial (rows e X) (rows e Y) s t).det) = 0 := by
    simp only [h e s,alt_zero]
  simp_rw [det_expand,altSum_sumL,contribution_eq _ _ _ F he,sumL_mul_right] at hh
  rw [atoms,sumL_flat]
  exact (mul_eq_zero.mp hh).resolve_right (rows_inv e hy)

end
end Rota.Six
