import Arithmetic.Rank.Ternary.TriSwitchBase
import Arithmetic.Rank.Profiles.NCPoly

/-!
# Arithmetic expressions as binary equations

A wire is named by its subexpression. The auxiliary alphabet contains
one common switch and its eleven internal variables. Constants are built
using only zero, one and addition.
-/
namespace RankGap.Ternary.Arithmetic

open NCPoly

variable {Γ R : Type*}

abbrev Token (Γ : Type*) := Expr Γ ⊕ Option Switch.Var
def wire (a : Expr Γ) : Atom (Token Γ) := .var (.inl a)
def sw : Atom (Token Γ) := .var (.inr none)
def reg (v : Switch.Var) : Token Γ := .inr (some v)

def literal : ℕ → List (Gate (Token Γ))
  | 0 => [⟨.add,.zero,.zero,wire (.nat 0)⟩]
  | n+1 => ⟨.add,wire (.nat n),.one,wire (.nat (n+1))⟩ :: literal n

def rules : Expr Γ → List (Gate (Token Γ))
  | .var _ => []
  | .nat n => literal n
  | .neg x => ⟨.add,wire x,wire (.neg x),.zero⟩ :: rules x
  | .add x y => ⟨.add,wire x,wire y,wire (.add x y)⟩ :: (rules x ++ rules y)
  | .mul x y => ⟨.mul,wire x,wire y,wire (.mul x y)⟩ :: (rules x ++ rules y)

variable [Ring R] (Y : Token Γ → R)

def input (i : Γ) := Y (.inl (.var i))

def solves (L : List (Gate (Token Γ))) := ∀ g ∈ L, g.residual Y = 0

theorem cons (g : Gate (Token Γ)) (L : List (Gate (Token Γ))) :
    solves Y (g :: L) ↔ g.residual Y = 0 ∧ solves Y L := by
  simp [solves]

theorem append (L M : List (Gate (Token Γ))) :
    solves Y (L ++ M) ↔ solves Y L ∧ solves Y M := by
  simp only [solves,List.mem_append]
  constructor
  · exact fun h => ⟨fun g hg => h g (.inl hg),fun g hg => h g (.inr hg)⟩
  · rintro ⟨a,b⟩ g (h|h)
    · exact a g h
    · exact b g h

theorem literal_read (n : ℕ) (h : solves Y (literal n)) :
    Y (.inl (.nat n)) = (n:R) := by
  induction n with
  | zero =>
    rw [literal,cons] at h
    have e : 0+0 - Y (.inl (.nat 0)) = 0 := h.1
    simpa using e
  | succ n ih =>
    rw [literal,cons] at h
    have e : Y (.inl (.nat n)) + 1 - Y (.inl (.nat (n+1))) = 0 := h.1
    rw [Nat.cast_succ,← ih h.2]
    exact (sub_eq_zero.mp e).symm

theorem read (a : Expr Γ) (h : solves Y (rules a)) :
    Y (.inl a) = eval (input Y) a := by
  induction a with
  | var _ => rfl
  | nat n => exact literal_read Y n h
  | neg a ih =>
    rw [rules,cons] at h
    have e : Y (.inl a) + Y (.inl (.neg a)) - 0 = 0 := h.1
    rw [sub_zero,ih h.2,add_comm] at e
    exact eq_neg_of_add_eq_zero_left e
  | add a b ia ib =>
    rw [rules,cons,append] at h
    have e : Y (.inl a)+Y (.inl b)-Y (.inl (.add a b)) = 0 := h.1
    rw [ia h.2.1,ib h.2.2] at e
    exact (sub_eq_zero.mp e).symm
  | mul a b ia ib =>
    rw [rules,cons,append] at h
    have e : Y (.inl (.mul a b))-Y (.inl a)*Y (.inl b) = 0 := h.1
    rw [ia h.2.1,ib h.2.2] at e
    exact sub_eq_zero.mp e

variable (X : Γ → R) (z : R) (A : Switch.Var → R)

def assign : Token Γ → R
  | .inl a => eval X a
  | .inr none => z
  | .inr (some i) => A i

theorem literal_ok (n : ℕ) : solves (assign X z A) (literal n) := by
  induction n with
  | zero => simp [solves,literal,Gate.residual,wire,Atom.eval,assign]
  | succ n ih =>
    rw [literal,cons]
    exact ⟨by simp [Gate.residual,wire,Atom.eval,assign],ih⟩

theorem rules_ok (a : Expr Γ) : solves (assign X z A) (rules a) := by
  induction a with
  | var _ => simp [rules,solves]
  | nat n => exact literal_ok X z A n
  | neg a ih =>
    rw [rules,cons]
    exact ⟨by simp [Gate.residual,wire,Atom.eval,assign,eval],ih⟩
  | add a b ia ib | mul a b ia ib =>
    rw [rules,cons,append]
    exact ⟨by simp [Gate.residual,wire,Atom.eval,assign,eval],ia,ib⟩

end RankGap.Ternary.Arithmetic
