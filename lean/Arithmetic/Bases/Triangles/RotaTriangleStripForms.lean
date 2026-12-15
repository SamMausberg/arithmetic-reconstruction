import Arithmetic.Bases.Triangles.RotaTriangleStripDef
import Mathlib.Tactic.FinCases

/-!
# The positive faces of the signed strip

Each initial oriented walk supplies three positive faces. Its outstanding
matching discrepancy is removed by two rounds of disjoint transpositions.
Every transposition has one additional formal vertex and two positive faces.
-/
noncomputable section
open scoped Classical
namespace Rota.Triangle.Strip
variable {Γ I : Type*}

abbrev Vertex (Γ I : Type*) := (Fin 3 × Γ) ⊕ (Fin 3 × I) ⊕ (Bool × Set I)
abbrev Moved (e : Equiv.Perm I) := {i : I // e i ≠ i}
abbrev Face (W : Walk Γ I) := I ⊕ I ⊕ I ⊕ Moved W.u ⊕ Moved W.v

def anchor (j : Fin 3) (x : Γ) : Vertex Γ I := .inl (j,x)
def aux (j : Fin 3) (i : I) : Vertex Γ I := .inr (.inl (j,i))
def bridge (r : Bool) (e : Equiv.Perm I) (i : I) : Vertex Γ I :=
  .inr (.inr (r,{i,e i}))

def side : Vertex Γ I → Fin 3
  | .inl p => p.1
  | .inr (.inl p) => p.1
  | .inr (.inr _) => 0

def fixed : Set (Vertex Γ I) := {x | x.isLeft}

def start (q : Γ) : Vertex Γ I → Γ
  | .inl p => p.2
  | .inr _ => q

namespace Walk
variable (W : Walk Γ I)

def left : Face W → Vertex Γ I
  | .inl i => aux 0 i
  | .inr (.inl i) => aux 0 i
  | .inr (.inr (.inl i)) => anchor 0 (W.a (W.next i))
  | .inr (.inr (.inr (.inl i))) => bridge false W.u i.val
  | .inr (.inr (.inr (.inr i))) => bridge true W.v i.val

def center : Face W → Vertex Γ I
  | .inl i => anchor 1 (W.b i)
  | .inr (.inl i) => aux 1 i
  | .inr (.inr (.inl i)) => aux 1 i
  | .inr (.inr (.inr (.inl i))) => aux 1 i.val
  | .inr (.inr (.inr (.inr i))) => aux 1 i.val

def right : Face W → Vertex Γ I
  | .inl i => aux 2 i
  | .inr (.inl i) => anchor 2 (W.c i)
  | .inr (.inr (.inl i)) => aux 2 (W.next i)
  | .inr (.inr (.inr (.inl i))) => aux 2 i.val
  | .inr (.inr (.inr (.inr i))) => aux 2 (W.u i.val)

def edge (t : Face W) (j : Fin 3) :=
  if j = 0 then W.left t else if j = 1 then W.center t else W.right t

@[simp] lemma edge0 (t : Face W) : W.edge t 0 = W.left t := rfl
@[simp] lemma edge1 (t : Face W) : W.edge t 1 = W.center t := rfl
@[simp] lemma edge2 (t : Face W) : W.edge t 2 = W.right t := rfl

lemma proper (t : Face W) (i : Fin 3) : side (W.edge t i) = i := by
  rcases t with a|a|a|a|a <;> fin_cases i <;> rfl

lemma linear01 (t u : Face W) (h₁ : W.left t = W.left u) (h₂ : W.center t = W.center u) :
    t = u := by
  rcases t with a|a|a|a|a <;> rcases u with b|b|b|b|b <;>
    simp [left,center,anchor,aux,bridge] at h₁ h₂ ⊢ <;>
    first | assumption | exact Subtype.ext h₂

lemma linear02 (t u : Face W) (h₁ : W.left t = W.left u) (h₂ : W.right t = W.right u) :
    t = u := by
  rcases t with a|a|a|a|a <;> rcases u with b|b|b|b|b <;>
    simp [left,right,anchor,aux,bridge] at h₁ h₂ ⊢ <;>
    first | assumption | exact Subtype.ext h₂

lemma linear12 (t u : Face W) (h₁ : W.center t = W.center u) (h₂ : W.right t = W.right u) :
    t = u := by
  rcases t with a|a|a|a|a <;> rcases u with b|b|b|b|b <;>
    simp [center,right,anchor,aux] at h₁ h₂ ⊢ <;>
    first | assumption | exact Subtype.ext h₁ | skip
  · subst a
    exact (b.property (W.fixed b.val h₂)).elim
  · subst a
    exact (b.property h₂).elim
  · subst b
    exact (a.property (W.fixed a.val h₂.symm)).elim
  · exact (a.property ((congrArg W.u h₁).trans h₂.symm)).elim
  · subst b
    exact (a.property h₂.symm).elim
  · exact (b.property ((congrArg W.u h₁.symm).trans h₂)).elim

lemma linear (t u : Face W) (i j : Fin 3) (hne : i ≠ j) (hi : W.edge t i = W.edge u i)
    (hj : W.edge t j = W.edge u j) : t = u := by
  fin_cases i <;> fin_cases j <;> first
    | exact (hne rfl).elim
    | exact W.linear01 t u hi hj | exact W.linear01 t u hj hi
    | exact W.linear02 t u hi hj | exact W.linear02 t u hj hi
    | exact W.linear12 t u hi hj | exact W.linear12 t u hj hi

lemma single (t : Face W) (i j : Fin 3)
    (hi : W.edge t i ∈ Strip.fixed) (hj : W.edge t j ∈ Strip.fixed) : i = j := by
  rcases t with a|a|a|a|a <;> fin_cases i <;> fin_cases j <;>
    first | rfl | contradiction

def faces : Positive (Vertex Γ I) (Face W) :=
  ⟨side,W.edge,Strip.fixed,W.proper,W.linear,W.single⟩

lemma fixed_start (q : Γ) : W.faces.Fixed (start q) := by
  rintro (⟨i,x⟩ | y) ha (⟨j,z⟩ | w) hb he <;>
    simp [faces,Strip.fixed,side,start] at ha hb he ⊢
  exact he

end Walk
end Rota.Triangle.Strip
