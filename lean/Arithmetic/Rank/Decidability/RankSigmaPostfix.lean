import Arithmetic.Rank.Decidability.RankSigmaTables
import Arithmetic.Rank.Profiles.NCPoly

/-!
Total postfix syntax. Opcodes 0,1,2,3,4 stand for a variable, a natural
literal, negation, addition and ordered multiplication. Unknown opcodes
are interpreted as multiplication and missing stack entries as zero.
The variable index is capped at the last allowed index.
-/
namespace RankUniversal.Postfix
open NCPoly

abbrev Token := ℕ × ℕ
abbrev Word := List Token
abbrev Grid := List (List Word)
abbrev Instance := ℕ × ℕ × ℕ × Grid

structure Ops (α : Type*) where
  var : ℕ → α
  lit : ℕ → α
  neg : α → α
  add : α → α → α
  mul : α → α → α

namespace Ops
variable {α β : Type*} (a : Ops α)

def top (s : List α) := s.getD 0 (a.lit 0)

def step (s : List α) (t : Token) : List α :=
  if t.1 = 0 then a.var t.2 :: s else
  if t.1 = 1 then a.lit t.2 :: s else
  if t.1 = 2 then a.neg (a.top s) :: s.tail else
  if t.1 = 3 then a.add (a.top s.tail) (a.top s) :: s.tail.tail else
    a.mul (a.top s.tail) (a.top s) :: s.tail.tail

def run (w : Word) := a.top (w.foldl a.step [])

structure Hom (a : Ops α) (b : Ops β) (f : α → β) : Prop where
  var : ∀ i, f (a.var i) = b.var i
  lit : ∀ i, f (a.lit i) = b.lit i
  neg : ∀ x, f (a.neg x) = b.neg (f x)
  add : ∀ x y, f (a.add x y) = b.add (f x) (f y)
  mul : ∀ x y, f (a.mul x y) = b.mul (f x) (f y)

namespace Hom
variable {a} {b : Ops β} {f : α → β} (h : a.Hom b f)
include h

theorem top_map (s : List α) : f (a.top s) = b.top (s.map f) := by
  cases s with
  | nil => exact h.lit 0
  | cons _ _ => rfl

theorem step_map (s : List α) (t : Token) :
    (a.step s t).map f = b.step (s.map f) t := by
  unfold step
  have ht (u : List α) : (u.map f).tail = u.tail.map f := by cases u <;> rfl
  split_ifs <;> simp only [List.map_cons,h.var,h.lit,h.neg,h.add,h.mul,h.top_map,ht]

theorem fold_map (w : Word) (s : List α) :
    (w.foldl a.step s).map f = w.foldl b.step (s.map f) := by
  induction w generalizing s with
  | nil => rfl
  | cons t w ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,h.step_map]

theorem run_map (w : Word) : f (a.run w) = b.run w := by
  rw [run,run,h.top_map,h.fold_map,List.map_nil]

end Hom
end Ops

def index (cap i : ℕ) : Fin (cap+1) := ⟨min i cap,Nat.lt_succ_of_le (min_le_right _ _)⟩

def syntaxOps (cap : ℕ) : Ops (Expr (Fin (cap+1))) where
  var i := .var (index cap i)
  lit := Expr.nat
  neg := Expr.neg
  add := Expr.add
  mul := Expr.mul

def word (s : Instance) (i j : ℕ) : Word := (s.2.2.2.getD i []).getD j []

def matrix (s : Instance) :
    Matrix (Fin s.2.1) (Fin s.2.2.1) (Expr (Fin (s.1+1))) :=
  Matrix.of fun i j => (syntaxOps s.1).run (word s i j)

def tableOps (p n cap : ℕ) (X : List Table) : Ops Table where
  var i := X.getD (min i cap) []
  lit := Table.nat n
  neg := Table.minus n
  add := Table.plus p n
  mul := Table.product p n n

noncomputable section
variable (K : Type*) [Field K]

def assignment (n cap : ℕ) (X : List Table) (i : Fin (cap+1)) :
    Matrix (Fin n) (Fin n) (Coeff.prime K) := Table.readMat K n n (X.getD i [])

def matOps (n cap : ℕ) (X : List Table) :
    Ops (Matrix (Fin n) (Fin n) (Coeff.prime K)) where
  var i := assignment K n cap X (index cap i)
  lit i := i
  neg := Neg.neg
  add := (·+·)
  mul := (·*·)

theorem expr_hom (n cap : ℕ) (X : List Table) :
    (syntaxOps cap).Hom (matOps K n cap X) (NCPoly.eval (assignment K n cap X)) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem table_hom (n cap : ℕ) (X : List Table) :
    (tableOps (ringChar K) n cap X).Hom (matOps K n cap X) (Table.readMat K n n) :=
  ⟨fun _ => rfl,Table.read_nat K n,Table.read_minus K n,Table.read_plus K n,
    Table.read_product K n n⟩

theorem evaluate (n cap : ℕ) (X : List Table) (w : Word) :
    Table.readMat K n n ((tableOps (ringChar K) n cap X).run w) =
      NCPoly.eval (assignment K n cap X) ((syntaxOps cap).run w) :=
  ((table_hom K n cap X).run_map w).trans ((expr_hom K n cap X).run_map w).symm

end

variable {ι : Type*}

def serialize (u : ι → ℕ) : Expr ι → Word
  | .var i => [(0,u i)]
  | .nat n => [(1,n)]
  | .neg a => serialize u a ++ [(2,0)]
  | .add a b => serialize u a ++ serialize u b ++ [(3,0)]
  | .mul a b => serialize u a ++ serialize u b ++ [(4,0)]

theorem serialize_fold {R : Type*} [Ring R] (u : ι → ℕ) (cap : ℕ) (p : Expr ι)
    (X : Fin (cap+1) → R) (s : List (Expr (Fin (cap+1)))) :
    ∃ e, (serialize u p).foldl (syntaxOps cap).step s = e :: s ∧
      eval X e = eval (fun i => X (index cap (u i))) p := by
  induction p generalizing s with
  | var i => exact ⟨.var (index cap (u i)),rfl,rfl⟩
  | nat n => exact ⟨.nat n,rfl,rfl⟩
  | neg a ih =>
    obtain ⟨e,he,hx⟩ := ih s
    refine ⟨.neg e,?_,by rw [eval,eval,hx]⟩
    rw [serialize,List.foldl_append,he]
    rfl
  | add a b ih jh =>
    obtain ⟨e,he,hx⟩ := ih s
    obtain ⟨d,hd,hy⟩ := jh (e::s)
    refine ⟨.add e d,?_,by rw [eval,eval,hx,hy]⟩
    rw [serialize,List.foldl_append,List.foldl_append,he,hd]
    rfl
  | mul a b ih jh =>
    obtain ⟨e,he,hx⟩ := ih s
    obtain ⟨d,hd,hy⟩ := jh (e::s)
    refine ⟨.mul e d,?_,by rw [eval,eval,hx,hy]⟩
    rw [serialize,List.foldl_append,List.foldl_append,he,hd]
    rfl

theorem eval_serialize {R : Type*} [Ring R] (u : ι → ℕ) (cap : ℕ) (p : Expr ι)
    (X : Fin (cap+1) → R) :
    eval X ((syntaxOps cap).run (serialize u p)) =
      eval (fun i => X (index cap (u i))) p := by
  obtain ⟨e,he,hx⟩ := serialize_fold u cap p X []
  rw [Ops.run,he]
  exact hx

end RankUniversal.Postfix
