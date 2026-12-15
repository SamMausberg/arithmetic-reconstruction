import Arithmetic.Rank.Ternary.TriRank

/-!
# Removing unused symbols

A finite list of gates may be written over an infinite term language.
Only the symbols occurring as inputs or outputs of gates are retained.
Every assignment restricts, and every restricted assignment extends,
with exactly the same residuals.
-/

namespace RankGap.Ternary.Support

open Module Transfer

noncomputable section
open scoped Classical

variable {Γ E R K V : Type*} [Ring R]

def vars : Atom Γ → Finset Γ
  | .var x => {x}
  | _ => ∅

def symbols (g : Gate Γ) := vars g.x ∪ vars g.y ∪ vars g.z

variable [Fintype E] (D : Circuit Γ E)

def used : Finset Γ := Finset.univ.biUnion (fun i => symbols (D i))

abbrev Wire := {x // x ∈ used D}

def shrink : Atom Γ → Atom (Wire D)
  | .zero => .zero
  | .one => .one
  | .var a => if h : a ∈ used D then .var ⟨a,h⟩ else .zero

def small : Circuit (Wire D) E := fun i =>
  ⟨(D i).op,shrink D (D i).x,shrink D (D i).y,shrink D (D i).z⟩

def restrict (X : Γ → R) : Wire D → R := fun a => X a.val

def extend (Y : Wire D → R) : Γ → R :=
  fun a => if h : a ∈ used D then Y ⟨a,h⟩ else 0

theorem section_eq (Y : Wire D → R) : restrict D (extend D Y) = Y := by
  funext a
  simp [restrict,extend,a.property]

theorem eval_shrink {a : Atom Γ} (h : vars a ⊆ used D) (X : Γ → R) :
    (shrink D a).eval (restrict D X) = a.eval X := by
  cases a with
  | zero | one => rfl
  | var z =>
    have t : z ∈ used D := h (by simp [vars])
    simp [shrink,t,Atom.eval,restrict]

theorem residual (X : Γ → R) (i : E) :
    (small D i).residual (restrict D X) = (D i).residual X := by
  have sub : symbols (D i) ⊆ used D := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,ha⟩
  have a := eval_shrink D (a:=(D i).x)
    ((Finset.subset_union_left.trans Finset.subset_union_left).trans sub) X
  have b := eval_shrink D (a:=(D i).y)
    ((Finset.subset_union_right.trans Finset.subset_union_left).trans sub) X
  have c := eval_shrink D (a:=(D i).z) (Finset.subset_union_right.trans sub) X
  cases h : (D i).op <;> simp only [small,Gate.residual,h,a,b,c]

theorem sat_iff (R : Type*) [Ring R] :
    (∃ Y : Wire D → R, Sat (small D) Y) ↔ ∃ X : Γ → R, Sat D X := by
  constructor
  · rintro ⟨Y,h⟩
    refine ⟨extend D Y,fun i => ?_⟩
    rw [← residual,section_eq,h i]
  · rintro ⟨X,h⟩
    refine ⟨restrict D X,fun i => ?_⟩
    rw [residual,h i]

theorem app_restrict [Field K] [AddCommGroup V] [Module K V]
    (X : Γ → End K V) {d : ℕ} (a : Approx D X d) :
    Approx (small D) (restrict D X) d := by
  intro i
  rw [residual]
  exact a i

end
end RankGap.Ternary.Support
