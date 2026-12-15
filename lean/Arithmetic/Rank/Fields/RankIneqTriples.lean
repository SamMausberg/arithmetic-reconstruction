import Arithmetic.Rank.Fields.RankIneqUpper
import Arithmetic.Rank.Comparisons.RankHomSelect
import Arithmetic.Rank.Decidability.RankGraphUpper

/-! A three-arrow pencil with signed binary coefficients is an instance
of the universal rank comparison problem. -/
namespace RankIneq.Triples
open RankUniversal RankUniversal.Postfix NCPoly RankHom Primrec
open RankUniversal.Graphs.Strict (sumExpr sumWords sumWords_prim sum_eval printed_sum)

abbrev Signs := Support × Support
abbrev Signed := ℕ × Signs × Signs

def sign (K : Type*) [Field K] (L : Support) (t i j : ℕ) : K :=
  if (t,i,j) ∈ L then 1 else 0

def coeff (K : Type*) [Field K] (n : ℕ) (L : Signs) : Fin 3 → Matrix (Fin n) (Fin n) K :=
  fun t => Matrix.of fun i j => sign K L.1 t i j - sign K L.2 t i j

def atom (L : Support) (t : Fin 3) (i j : ℕ) : Expr (Fin 3) :=
  if (t.val,i,j) ∈ L then .var t else 0

def polynomial (n : ℕ) (L : Signs) : Matrix (Fin n) (Fin n) (Expr (Fin 3)) :=
  Matrix.of fun i j => sumExpr ((List.finRange 3).map fun t =>
    atom L.1 t i j - atom L.2 t i j)

def token (L : Support) (t i j : ℕ) : Word :=
  if (t,i,j) ∈ L then [(0,t)] else [(1,0)]

def code (L : Signs) (i j : ℕ) : Word := sumWords ((List.range 3).map fun t =>
  token L.1 t i j ++ token L.2 t i j ++ [(2,0),(3,0)])

def frame (n : ℕ) (L : Signs) : Frame :=
  (n,n,(List.range n).map fun i => (List.range n).map (code L i))

def task (s : Signed) : Input := (2,frame s.1 s.2.1,frame s.1 s.2.2)

theorem printed_atom (L : Support) (t : Fin 3) (i j : ℕ) :
    serialize Fin.val (atom L t i j) = token L t i j := by
  rw [atom,token]
  split_ifs <;> rfl

theorem printed_code (n : ℕ) (L : Signs) (i j : Fin n) :
    serialize Fin.val (polynomial n L i j) = code L i j := by
  rw [polynomial,Matrix.of_apply,printed_sum,code,←List.map_coe_finRange,
    List.map_map,List.map_map]
  apply congrArg sumWords
  apply congrArg (fun f => (List.finRange 3).map f)
  funext t
  change serialize Fin.val (atom L.1 t i j) ++
    (serialize Fin.val (atom L.2 t i j) ++ [(2,0)]) ++ [(3,0)] = _
  rw [printed_atom,printed_atom]
  simp [List.append_assoc]

theorem printed_frame (n : ℕ) (L : Signs) :
    (2,frame n L) = Postfix.data 2 Fin.val (polynomial n L) (List.finRange n)
      (List.finRange n) := by
  simp only [frame,Postfix.data,List.length_finRange,grid,printed_code,range_map]

variable {K : Type*} [Field K] {d : ℕ} (X : Fin 3 → Matrix (Fin d) (Fin d) K)

theorem atom_eval (L : Support) (t : Fin 3) (i j : ℕ) (u v : Fin d) :
    eval X (atom L t i j) u v = sign K L t i j * X t u v := by
  rw [atom,sign]; split_ifs <;> simp

theorem expanded (n : ℕ) (L : Signs) :
    expand (polynomial n L) X = pencil (coeff K n L) X := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [expand_apply,polynomial,Matrix.of_apply,sum_eval,List.map_map]
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  simp only [pencil,Matrix.of_apply,coeff,Matrix.sum_apply,Function.comp_apply,
    eval_sub,Matrix.sub_apply,atom_eval,sub_mul]

theorem rank_frame (n : ℕ) (L : Signs) :
    NCPoly.rank (matrix (2,frame n L)) X = (pencil (coeff K n L) X).rank := by
  have hf : frame n L = (Postfix.data 2 Fin.val (polynomial n L) (List.finRange n)
      (List.finRange n)).2 := congrArg Prod.snd (printed_frame n L)
  rw [hf]
  change NCPoly.rank (matrix (Postfix.data 2 Fin.val (polynomial n L) (List.finRange n)
      (List.finRange n))) X = _
  have hv : Covers (List.finRange n) := by intro i; simp
  have he : (fun i : Fin 3 => X (index 2 i.val)) = X := by
    funext i
    exact congrArg X (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt)))
  rw [data_rank _ _ _ hv hv,he,NCPoly.rank,expanded]

theorem holds (K : Type*) [Field K] (s : Signed) :
    Holds K (task s) ↔ RankHom.Order (coeff K s.1 s.2.1) (coeff K s.1 s.2.2) := by
  rw [RankHom.order_iff,square_tests]
  refine forall_congr' fun n => forall_congr' fun X => ?_
  rw [← rank_frame,← rank_frame]
  rfl

end RankIneq.Triples
