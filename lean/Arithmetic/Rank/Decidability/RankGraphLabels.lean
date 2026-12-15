import Arithmetic.Rank.Decidability.RankGraphGrid

/-!
A faithful listing of the signed quadratic compiler. The only order
choice affecting syntax is the sum over the matrix row set. We use
increasing integers and prove equality of every evaluated equation.
-/
namespace RankUniversal.Graphs.Front
open NCPoly Postfix
noncomputable section
open scoped Classical

variable (s : Instance)

def variableName : Var (matrix s) → ℕ
  | .input a => input a
  | .wire p => wireName (key p.val)
  | .left i j => lhs i j
  | .right i j => rhs i j
  | .middle i j => mid i j
  | .out i => out i

def equationName : Test (matrix s) → ℕ
  | .arithmetic p => wireName (key p.val)
  | .factor i j => lhs i j
  | .middle i j => mid i j
  | .idempotent i => out i

theorem variable_injective : Function.Injective (variableName s) := by
  intro x y h
  cases x <;> cases y <;>
    simp [variableName,input,wireName,lhs,rhs,mid,out,Nat.pair_eq_pair,
      key_injective.eq_iff,Fin.val_inj,Subtype.val_inj] at h ⊢ <;> exact h

theorem equation_injective : Function.Injective (equationName s) := by
  intro x y h
  cases x <;> cases y <;>
    simp [equationName,wireName,lhs,mid,out,Nat.pair_eq_pair,
      key_injective.eq_iff,Fin.val_inj,Subtype.val_inj] at h ⊢ <;> exact h

def increasingRule : Test (matrix s) → Equation (Var (matrix s))
  | .factor i j => ⟨false,wire (matrix s) (matrix s i j),none⟩ ::
      (List.finRange s.2.1).map fun r => ⟨true,some (.left i r),some (.middle r j)⟩
  | t => rule (matrix s) t

def gates : Gates (Var (matrix s)) (Test (matrix s)) (Fin s.2.1) :=
  ⟨increasingRule s,Var.out⟩

theorem values {R : Type*} [Ring R] (Y : Var (matrix s) → R) (t : Test (matrix s)) :
    eqValue Y ((gates s).equation t) = eqValue Y ((compile (matrix s)).equation t) := by
  cases t with
  | arithmetic p => rfl
  | middle i j => rfl
  | idempotent i => rfl
  | factor i j =>
    rw [factor_value]
    simp [gates,increasingRule,eqValue,Term.value,atWire,Function.comp_def,
      ←List.ofFn_eq_map,List.sum_ofFn,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem sat {R : Type*} [Ring R] (Y : Var (matrix s) → R) :
    (gates s).Sat Y ↔ (compile (matrix s)).Sat Y := by
  simp only [Gates.Sat,values]

theorem approx {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (Y : Var (matrix s) → Module.End K W) (d : ℕ) :
    (gates s).Approx Y d ↔ (compile (matrix s)).Approx Y d := by
  simp only [Gates.Approx,values]

def factorCode (p : ℕ × ℕ) : Named :=
  (lhs p.1 p.2,self (entry s p.1 p.2).1 ::
    (List.range s.2.1).map fun i => (true,some (lhs p.1 i),some (mid i p.2)))

def middleCode (p : ℕ × ℕ) : Named :=
  (mid p.1 p.2,[(false,some (mid p.1 p.2),none),(true,some (out p.1),some (rhs p.1 p.2))])

def idemCode (i : ℕ) : Named :=
  (out i,[(false,some (out i),some (out i)),(true,some (out i),none)])

def named (t : Test (matrix s)) :=
  (equationName s t,((gates s).equation t).map (termCode (variableName s)))

theorem wire_code {p : Expr (Fin (s.1+1))} (h : p ∈ nodes (matrix s)) :
    (wire (matrix s) p).map (variableName s) = some (wireName (key p)) := by
  rw [wire,dif_pos h]
  rfl

theorem named_arithmetic (p : {p // p ∈ nodes (matrix s)}) :
    named s (.arithmetic p) = arith p.val := by
  rcases p with ⟨p,h⟩
  have hb {a : Expr (Fin (s.1+1))} (ha : a ∈ parts p) :=
    wire_code s (closed_nodes (matrix s) h ha)
  have hp := wire_code s h
  cases p with
  | var i => simp [named,equationName,gates,increasingRule,rule,arithmetic,termCode,hp,
      arith,self,variableName]
  | nat n => simp [named,equationName,gates,increasingRule,rule,arithmetic,termCode,hp,
      arith,self]
  | neg a =>
    have ha := hb (a := a) (by simp [parts,self_part])
    simp [named,equationName,gates,increasingRule,rule,arithmetic,termCode,hp,ha,arith,self]
  | add a b =>
    have ha := hb (a := a) (by simp [parts,self_part])
    have hc := hb (a := b) (by simp [parts,self_part])
    simp [named,equationName,gates,increasingRule,rule,arithmetic,termCode,hp,ha,hc,arith,self]
  | mul a b =>
    have ha := hb (a := a) (by simp [parts,self_part])
    have hc := hb (a := b) (by simp [parts,self_part])
    simp [named,equationName,gates,increasingRule,rule,arithmetic,termCode,hp,ha,hc,arith,self]

theorem named_factor (i : Fin s.2.1) (j : Fin s.2.2.1) :
    named s (.factor i j) = factorCode s (i.val,j.val) := by
  have hp := wire_code s (output_node (matrix s) i j)
  simp [named,equationName,gates,increasingRule,termCode,hp,factorCode,self,entry_eq,report,
    ←List.map_coe_finRange,List.map_map,Function.comp_def,variableName]

theorem named_middle (i : Fin s.2.1) (j : Fin s.2.2.1) :
    named s (.middle i j) = middleCode (i.val,j.val) := rfl

theorem named_idem (i : Fin s.2.1) :
    named s (.idempotent i) = idemCode i := rfl

end
end RankUniversal.Graphs.Front
