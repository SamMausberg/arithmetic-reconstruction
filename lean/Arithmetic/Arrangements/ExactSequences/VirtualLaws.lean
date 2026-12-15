import Arithmetic.Arrangements.ExactSequences.VirtualTyped

/-! A finite, uniformly computable list of matrix equations. -/
noncomputable section
namespace Virtual.Syntax
open NCPoly Primrec RankUniversal.Postfix

structure Laws where
  polys : Input → List (Expr ℕ)
  print : Primrec fun x => (polys x).map (serialize _root_.id)

namespace Laws
variable {I J : Shape} {R : Type*} [Ring R]

def holds (L : Laws) (x : Input) (V : ℕ → R) := ∀ p ∈ L.polys x, eval V p = 0

def join (L M : Laws) : Laws where
  polys x := L.polys x ++ M.polys x
  print := (list_append.comp L.print M.print).of_eq (fun _ => List.map_append.symm)

def all (L : Fin 3 → Laws) := (L 0).join ((L 1).join (L 2))

def zeros (A : Term I J) : Laws where
  polys x := (I.items x).flatMap (fun i => (J.items x).map (A.cell x i))
  print := by
    obtain ⟨f,hf,ef⟩ := A.witness
    have h : Primrec₂ (fun x (i : ℕ) => (J.ids x).map fun j => f (x,i,j)) :=
      Primrec₂.mk (list_map (J.print.comp fst)
        (Primrec₂.mk (hf.comp ((fst.comp fst).pair ((snd.comp fst).pair snd)))))
    apply (list_flatMap I.print h).of_eq
    intro x
    simp only [Shape.ids,List.flatMap_map,List.map_flatMap,List.map_map,
      Function.comp_def,ef]

def eqn (A B : Term I J) := zeros (A.sub B)

variable (x : Input) (V : ℕ → R)
@[simp] theorem join_iff (L M : Laws) :
    (L.join M).holds x V ↔ L.holds x V ∧ M.holds x V := by
  simp only [holds,join,List.forall_mem_append]

@[simp] theorem all_iff (L : Fin 3 → Laws) :
    (all L).holds x V ↔ ∀ i, (L i).holds x V := by
  rw [all,join_iff,join_iff]
  constructor
  · rintro ⟨h0,h1,h2⟩ i
    fin_cases i <;> assumption
  · exact fun h => ⟨h 0,h 1,h 2⟩

theorem zeros_iff (A : Term I J) :
    (zeros A).holds x V ↔ A.read x V = 0 := by
  rw [← Matrix.ext_iff]
  simp [holds,zeros,Term.read,I.covers,J.covers]
  constructor
  · exact fun h i j => h _ i j rfl
  · rintro h _ i j rfl
    exact h i j

@[simp] theorem eqn_iff (A B : Term I J) :
    (eqn A B).holds x V ↔ A.read x V = B.read x V := by
  rw [eqn,zeros_iff,Term.read_sub,sub_eq_zero]

end Laws
end Virtual.Syntax
