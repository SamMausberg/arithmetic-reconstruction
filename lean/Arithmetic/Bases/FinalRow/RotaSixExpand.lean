import Arithmetic.Bases.FinalRow.RotaSixLists
import Arithmetic.Bases.FinalRow.RotaSixPerms

/-! The six triples and their determinant. Rotating the triple to
put the tested coordinate last preserves the local orientation. -/
open Matrix Finset
namespace Rota.Six

def D : I → Fin 3 → I :=
  ![![0,1,3], ![1,2,5], ![2,4,5], ![2,3,4], ![0,3,4], ![0,1,5]]

def two (a b : I) : List Pair := [((a,b),1), ((b,a),-1)]

def rowChoices (i j : I) : List Pair :=
  if j = D i 0 then two (D i 1) (D i 2) else
  if j = D i 1 then two (D i 2) (D i 0) else
  if j = D i 2 then two (D i 0) (D i 1) else []

def valid (h : Word) : Bool := letters.all fun i => !(rowChoices i (h i)).isEmpty

def usable : List Word :=
  [![1,5,4,2,3,0],
   ![1,5,2,4,3,0],
   ![1,2,5,4,3,0],
   ![3,1,5,2,4,0],
   ![1,5,2,3,4,0],
   ![1,2,5,3,4,0],
   ![3,5,4,2,0,1],
   ![3,5,2,4,0,1],
   ![3,2,5,4,0,1],
   ![0,5,4,2,3,1],
   ![0,5,2,4,3,1],
   ![0,2,5,4,3,1],
   ![0,5,2,3,4,1],
   ![0,2,5,3,4,1],
   ![3,1,4,2,0,5],
   ![1,2,4,3,0,5],
   ![3,1,2,4,0,5],
   ![0,1,4,2,3,5],
   ![0,1,2,4,3,5],
   ![0,1,2,3,4,5]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma usable_eq : usable = permList.filter valid := by
  apply List.map_injective_iff.mpr Bits.word_inj
  decide +kernel

def assignments (h : Word) := tuples fun i => rowChoices i (h i)

abbrev Signed := Job × ℤ

def coef (h : Word) (w : Choices) : ℤ :=
  wordSign h * ((w 0).2 * (w 1).2 * (w 2).2 * (w 3).2 * (w 4).2 * (w 5).2)

theorem coef_eq (h : Word) (w : Choices) :
    coef h w = wordSign h * ∏ i, (w i).2 := by rw [Fin.prod_univ_six,coef]

def signed (h : Word) (w : Choices) : Signed :=
  ((fun i ↦ (w i).1.1, fun i ↦ (w i).1.2), coef h w)

def terms : List Signed := usable.flatMap (fun h ↦ (assignments h).map (signed h))

variable {K : Type*} [Field K]

def trial (X Y : Mat K) (s t : Perm) : Mat K :=
  Matrix.of (fun i j ↦ sumL (rowChoices i j) (fun z ↦
    (z.2 : K) * X z.1.1 (s i) * Y z.1.2 (t i)))

def test (X : Mat K) (w : Word) (s : Perm) := ∏ i, X (w i) (s i)

def raw (z : Signed) (X Y : Mat K) (s t : Perm) :=
  (z.2 : K) * test X z.1.1 s * test Y z.1.2 t

theorem term_eq (X Y : Mat K) (s t : Perm) (h : Word) :
    (wordSign h : K) * (∏ i, trial X Y s t i (h i)) =
    sumL (assignments h) (fun w ↦ raw (signed h w) X Y s t) := by
  let U (i : I) := rowChoices i (h i)
  let f (i : I) (z : Pair) := (z.2 : K) * X z.1.1 (s i) * Y z.1.2 (t i)
  have he (i : I) : trial X Y s t i (h i) = sumL (U i) (f i) := rfl
  simp_rw [he, ← sumL_tuples, ← sumL_mul_left]
  apply sumL_congr
  intro w
  simp only [f, prod_mul_distrib, raw, signed, coef_eq, Int.cast_mul, Int.cast_prod, test,
    mul_assoc]

lemma off_mask (X Y : Mat K) (s t : Perm) (h : Word) (hn : ¬ valid h = true) :
    (wordSign h : K) * (∏ i, trial X Y s t i (h i)) = 0 := by
  simp only [valid, List.all_eq_true] at hn
  push_neg at hn
  obtain ⟨i,_,hi⟩ := hn
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases he : rowChoices i (h i) with
  | nil => simp [trial, he]
  | cons => simp [he] at hi

theorem det_expand (X Y : Mat K) (s t : Perm) :
    (trial X Y s t).det = sumL terms (fun z ↦ raw z X Y s t) := by
  simp only [terms, sumL_flat, sumL_map, ← term_eq]
  rw [usable_eq, sumL_filter _ _ _ (off_mask X Y s t), sumL, permList_sum,
    ← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, wordSign_perm]

end Rota.Six
