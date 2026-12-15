import Arithmetic.Rank.Profiles.NCGates
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Finset.Union

/-!
Compile a finite block matrix of noncommutative polynomial expressions.
Every distinct subexpression is assigned one wire. Additional variables
encode block factorizations A·diag(E)·B, with middle = diag(E)·B.
-/

namespace NCPoly
noncomputable section
open scoped Classical

variable {ι σ τ : Type*}

def parts : Expr ι → Finset (Expr ι)
  | .var i => {.var i}
  | .nat n => {.nat n}
  | .neg a => insert (.neg a) (parts a)
  | .add a b => insert (.add a b) (parts a ∪ parts b)
  | .mul a b => insert (.mul a b) (parts a ∪ parts b)

theorem self_part (p : Expr ι) : p ∈ parts p := by cases p <;> simp [parts]

theorem closed_parts {p q : Expr ι} (hp : p ∈ parts q) : parts p ⊆ parts q := by
  induction q with
  | var i =>
    simp only [parts,Finset.mem_singleton] at hp
    subst p
    exact Finset.Subset.refl _
  | nat n =>
    simp only [parts,Finset.mem_singleton] at hp
    subst p
    exact Finset.Subset.refl _
  | neg a ha =>
    rw [parts, Finset.mem_insert] at hp
    rcases hp with hp|hp
    · subst p; exact Finset.Subset.refl _
    · rw [parts]; exact (ha hp).trans (Finset.subset_insert _ _)
  | add a b ha hb =>
    rw [parts,Finset.mem_insert,Finset.mem_union] at hp
    rcases hp with hp|hp|hp
    · subst p; exact Finset.Subset.refl _
    · rw [parts]
      exact (ha hp).trans ((Finset.subset_union_left).trans (Finset.subset_insert _ _))
    · rw [parts]
      exact (hb hp).trans ((Finset.subset_union_right).trans (Finset.subset_insert _ _))
  | mul a b ha hb =>
    rw [parts,Finset.mem_insert,Finset.mem_union] at hp
    rcases hp with hp|hp|hp
    · subst p; exact Finset.Subset.refl _
    · rw [parts]
      exact (ha hp).trans ((Finset.subset_union_left).trans (Finset.subset_insert _ _))
    · rw [parts]
      exact (hb hp).trans ((Finset.subset_union_right).trans (Finset.subset_insert _ _))

variable [Fintype σ] [Fintype τ] (F : Matrix σ τ (Expr ι))

def nodes : Finset (Expr ι) :=
  Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => parts (F i j)

theorem output_node (i : σ) (j : τ) : F i j ∈ nodes F := by
  simp only [nodes,Finset.mem_biUnion,Finset.mem_univ,true_and]
  exact ⟨i,j,self_part _⟩

theorem closed_nodes {a b : Expr ι} (h : a ∈ nodes F) (h' : b ∈ parts a) :
    b ∈ nodes F := by
  simp only [nodes,Finset.mem_biUnion,Finset.mem_univ,true_and] at h ⊢
  obtain ⟨i,j,hij⟩ := h
  exact ⟨i,j,closed_parts hij h'⟩

inductive Var (F : Matrix σ τ (Expr ι)) where
  | input (a : ι)
  | wire (p : {p // p ∈ nodes F})
  | left (i r : σ)
  | right (r : σ) (j : τ)
  | middle (r : σ) (j : τ)
  | out (r : σ)
  deriving Fintype

inductive Test (F : Matrix σ τ (Expr ι)) where
  | arithmetic (p : {p // p ∈ nodes F})
  | factor (i : σ) (j : τ)
  | middle (r : σ) (j : τ)
  | idempotent (r : σ)
  deriving Fintype

def wire (p : Expr ι) : Option (Var F) :=
  if hp : p ∈ nodes F then some (.wire ⟨p,hp⟩) else none

def arithmetic (p : Expr ι) : Equation (Var F) :=
  ⟨false,wire F p,none⟩ ::
    match p with
    | .var a => [⟨true,some (.input a),none⟩]
    | .nat n => List.replicate n ⟨true,none,none⟩
    | .neg a => [⟨false,wire F a,none⟩]
    | .add a b => [⟨true,wire F a,none⟩,⟨true,wire F b,none⟩]
    | .mul a b => [⟨true,wire F a,wire F b⟩]

def rule : Test F → Equation (Var F)
  | .arithmetic p => arithmetic F p.val
  | .factor i j =>
    ⟨false,wire F (F i j),none⟩ ::
      Finset.univ.toList.map fun r => ⟨true,some (.left i r),some (.middle r j)⟩
  | .middle r j =>
    [⟨false,some (.middle r j),none⟩,⟨true,some (.out r),some (.right r j)⟩]
  | .idempotent r =>
    [⟨false,some (.out r),some (.out r)⟩,⟨true,some (.out r),none⟩]

def compile : Gates (Var F) (Test F) σ where
  equation := rule F
  output := Var.out

section Values
variable {R : Type*} [Ring R] (Y : Var F → R)

def atWire (p : Expr ι) : R := readVar Y (wire F p)

@[simp] theorem atWire_of_mem {p : Expr ι} (h : p ∈ nodes F) :
    atWire F Y p = Y (.wire ⟨p,h⟩) := by simp [atWire,wire,h]

def operator : Expr ι → R
  | .var i => Y (.input i)
  | .nat n => n
  | .neg a => -atWire F Y a
  | .add a b => atWire F Y a + atWire F Y b
  | .mul a b => atWire F Y a * atWire F Y b

theorem arithmetic_value (p : Expr ι) :
    eqValue Y (arithmetic F p) = atWire F Y p - operator F Y p := by
  cases p with
  | var i => simp [arithmetic,atWire,operator,Term.value,sub_eq_add_neg]
  | nat n =>
    simp [arithmetic,atWire,operator,eqValue,Term.value,List.sum_replicate,
      nsmul_eq_mul,sub_eq_add_neg]
  | neg a => simp [arithmetic,atWire,operator,Term.value]
  | add a b =>
    simp [arithmetic,atWire,operator,Term.value,sub_eq_add_neg]
    abel
  | mul a b => simp [arithmetic,atWire,operator,Term.value,sub_eq_add_neg]

theorem factor_value (i : σ) (j : τ) :
    eqValue Y ((compile F).equation (.factor i j)) =
      atWire F Y (F i j) - ∑ r, Y (.left i r) * Y (.middle r j) := by
  simp [compile,rule,eqValue,Term.value,atWire,Function.comp_def,Finset.sum_map_toList,
    Finset.sum_neg_distrib,sub_eq_add_neg]

theorem middle_value (i : σ) (j : τ) :
    eqValue Y ((compile F).equation (.middle i j)) =
      Y (.middle i j) - Y (.out i) * Y (.right i j) := by
  simp [compile,rule,Term.value,sub_eq_add_neg]

theorem idempotent_value (i : σ) :
    eqValue Y ((compile F).equation (.idempotent i)) =
      Y (.out i) * Y (.out i) - Y (.out i) := by
  simp [compile,rule,Term.value,sub_eq_add_neg]

end Values
end
end NCPoly
