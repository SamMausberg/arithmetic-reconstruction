import Arithmetic.Arrangements.ExactSequences.VirtualShape

/-!
A typed collection of polynomial matrices with a primitive recursive
way to print each entry. Variable numbers are left unbounded at this stage.
-/
noncomputable section
namespace Virtual.Syntax
open NCPoly Primrec RankUniversal RankUniversal.Postfix RankUniversal.Graphs.Strict
abbrev Loc := Input × ℕ × ℕ

structure Term (I J : Shape) where
  cell : ∀ x, Matrix (I.ty x) (J.ty x) (Expr ℕ)
  witness : ∃ f : Loc → Word, Primrec f ∧ ∀ x i j,
    f (x,I.code x i,J.code x j) = serialize _root_.id (cell x i j)

namespace Term
variable {I J L : Shape} {R : Type*} [Ring R]

def read (A : Term I J) (x : Input) (V : ℕ → R) := evalMatrix (A.cell x) V

def zero (I J : Shape) : Term I J where
  cell _ := 0
  witness := ⟨_,const [(1,0)],fun _ _ _ => rfl⟩

def one (I : Shape) : Term I I where
  cell _ := 1
  witness := by
    refine ⟨fun z => if z.2.1 = z.2.2 then [(1,1)] else [(1,0)],
      Primrec.ite (Primrec.eq.comp (fst.comp snd) (snd.comp snd)) (const _) (const _),?_⟩
    intro x i j
    simp only [Matrix.one_apply, (I.inj x).eq_iff]
    split_ifs <;> rfl

def label (a i j : ℕ) := Nat.pair a (Nat.pair i j)
def var (I J : Shape) (a : ℕ) : Term I J where
  cell x := Matrix.of fun i j => .var (label a (I.code x i) (J.code x j))
  witness := by
    refine ⟨fun z => [(0,label a z.2.1 z.2.2)],?_,fun _ _ _ => rfl⟩
    exact list_cons.comp ((const 0).pair (Primrec₂.natPair.comp (const a)
      (Primrec₂.natPair.comp (fst.comp snd) (snd.comp snd)))) (const [])

def add (A B : Term I J) : Term I J where
  cell x := A.cell x + B.cell x
  witness := by
    obtain ⟨f,hf,ef⟩ := A.witness
    obtain ⟨g,hg,eg⟩ := B.witness
    refine ⟨_, list_append.comp (list_append.comp hf hg) (const [(3,0)]),?_⟩
    intro x i j
    rw [ef,eg]
    rfl

def sub (A B : Term I J) : Term I J where
  cell x := (A.cell x) - (B.cell x)
  witness := by
    obtain ⟨f,hf,ef⟩ := A.witness
    obtain ⟨g,hg,eg⟩ := B.witness
    refine ⟨_,list_append.comp (list_append.comp hf (list_append.comp hg
      (const [(2,0)]))) (const [(3,0)]),?_⟩
    intro x i j
    rw [ef,eg]
    rfl

def mul (A : Term I J) (B : Term J L) : Term I L where
  cell x := Matrix.of fun i j => sumExpr ((J.items x).map fun k => A.cell x i k * B.cell x k j)
  witness := by
    obtain ⟨f,hf,ef⟩ := A.witness
    obtain ⟨g,hg,eg⟩ := B.witness
    let part (z : Loc) (k : ℕ) :=
      f (z.1,z.2.1,k) ++ g (z.1,k,z.2.2) ++ [(4,0)]
    have hp : Primrec₂ part := Primrec₂.mk (list_append.comp (list_append.comp
      (hf.comp ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair snd)))
      (hg.comp ((fst.comp fst).pair (snd.pair (snd.comp (snd.comp fst)))))) (const _))
    refine ⟨_, sumWords_prim.comp (list_map (J.print.comp fst) hp),?_⟩
    intro x i j
    simp only [Matrix.of_apply, printed_sum, List.map_map, Function.comp_def, part, ef, eg]
    rfl

variable (A B : Term I J) (C : Term J L) (x : Input) (V : ℕ → R)
@[simp] theorem read_zero : (zero I J).read x V = 0 := by ext; simp [read,zero]
@[simp] theorem read_one : (one I).read x V = 1 := by
  ext i j
  simp only [read,one,evalMatrix_apply,Matrix.one_apply]
  split_ifs <;> simp
@[simp] theorem read_var (a : ℕ) (i : I.ty x) (j : J.ty x) :
    (var I J a).read x V i j = V (label a (I.code x i) (J.code x j)) := rfl
@[simp] theorem read_add : (A.add B).read x V = A.read x V + B.read x V := rfl
@[simp] theorem read_sub : (A.sub B).read x V = A.read x V - B.read x V := by
  ext
  simp [read,sub]
@[simp] theorem read_mul : (A.mul C).read x V = A.read x V * C.read x V := by
  ext i j
  have hu : (J.items x).toFinset = Finset.univ := by ext; simp [J.covers]
  simp only [read,mul,evalMatrix_apply,Matrix.of_apply,sum_eval,List.map_map,
    Matrix.mul_apply, ← hu,List.sum_toFinset _ (J.nodup x)]
  rfl
end Term
end Virtual.Syntax
