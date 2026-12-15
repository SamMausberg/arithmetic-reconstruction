import Arithmetic.Rank.Decidability.RankSigmaTests

/-!
Computable flattening of stacks and block-diagonal sums. The column
type in the reduction is fixed; each of the two arrays of zero blocks
can be printed by appending a fixed word list to each appropriate row.
-/
namespace RankUniversal.Postfix
open NCPoly Polynomial Machine Primrec
noncomputable section

def together {α β : Type*} (a : List α) (b : List β) : List (α ⊕ β) :=
  a.map Sum.inl ++ b.map Sum.inr

theorem Covers.plus {α β : Type*} {a : List α} {b : List β}
    (ha : Covers a) (hb : Covers b) : Covers (together a b) := by
  rintro (x|y)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,ha x,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨y,hb y,rfl⟩)

section Array
variable {σ τ σ' τ' ι : Type*} (u : ι → ℕ) (a : List σ) (c : List τ)
  (a' : List σ') (c' : List τ')

theorem grid_stack (f : σ → Expr ι) :
    grid u (stack f) a [()] = (a.map (fun i => serialize u (f i))).map (fun w => [w]) := by
  simp [grid,stack,Function.comp_def]

def blanks (d : ℕ) : List Word := List.replicate d [(1,0)]

theorem grid_sum (F : Matrix σ τ (Expr ι)) (G : Matrix σ' τ' (Expr ι)) :
    grid u (diagSum F G) (together a a') (together c c') =
      ((grid u F a c).map (fun w => w ++ blanks c'.length)) ++
      ((grid u G a' c').map (fun w => blanks c.length ++ w)) := by
  simp [grid,together,diagSum,Function.comp_def,List.map_const',blanks]
  rfl

theorem grid_length (F : Matrix σ τ (Expr ι)) :
    (grid u F a c).length = a.length := by simp [grid]

end Array

structure Block (b : Box Unit) where
  R : ℕ → Type
  C : Type
  F : ∀ n, Matrix (R n) C (Expr (Letter (Source b n)))
  rows : ∀ n, List (R n)
  cols : List C
  row_cover : ∀ n, Covers (rows n)
  col_cover : Covers cols
  printed : Primrec (fun n => grid (name b n) (F n) (rows n) cols)

namespace Block
variable {b : Box Unit}

def sum (s t : Block b) : Block b where
  R n := s.R n ⊕ t.R n
  C := s.C ⊕ t.C
  F n := diagSum (s.F n) (t.F n)
  rows n := together (s.rows n) (t.rows n)
  cols := together s.cols t.cols
  row_cover n := (s.row_cover n).plus (t.row_cover n)
  col_cover := s.col_cover.plus t.col_cover
  printed := by
    simp only [grid_sum]
    exact list_append.comp
      (list_map s.printed (Primrec₂.mk (list_append.comp snd (const (blanks t.cols.length)))))
      (list_map t.printed (Primrec₂.mk (list_append.comp (const (blanks s.cols.length)) snd)))

def column (b : Box Unit) (R : ℕ → Type)
    (f : ∀ n, R n → Expr (Letter (Source b n))) (rows : ∀ n, List (R n))
    (h : ∀ n, Covers (rows n))
    (hw : Primrec (fun n => (rows n).map (fun i => serialize (name b n) (f n i)))) :
    Block b where
  R := R
  C := Unit
  F n := stack (f n)
  rows := rows
  cols := [()]
  row_cover := h
  col_cover := by rintro ⟨⟩; simp
  printed := by
    simp only [grid_stack]
    exact list_map hw (Primrec₂.mk (list_cons.comp snd (const [])))

def checked (b : Box Unit) : Block b :=
  column b (fun n => Failure (Source b n)) (fun n => rel (b.closed n).slow)
    (tests b) (covers_tests b) (test_words b)

def output (b : Box Unit) : Block b :=
  column b (fun _ => Option Bool) (fun _ => target) (fun _ => [none,some false,some true])
    (by rintro n (_|(_|_)) <;> simp)
    (by exact const ([none,some false,some true].map (fun i => serialize (name b 0) (target i))))

def objective (b : Box Unit) : Block b :=
  let a := checked b
  let c := sum a a
  let d := sum c c
  let t := sum d d
  sum (output b) (sum t (sum t t))

def instanceData (s : Block b) (n : ℕ) : Instance :=
  data (cap b n) (name b n) (s.F n) (s.rows n) s.cols

theorem instance_prim (s : Block b) : Primrec s.instanceData := by
  have h : Primrec (fun n => (s.rows n).length) :=
    (list_length.comp s.printed).of_eq (fun _ => grid_length _ _ _ _)
  exact (cap_prim b).pair (h.pair ((const s.cols.length).pair s.printed))

end Block
end
end RankUniversal.Postfix
