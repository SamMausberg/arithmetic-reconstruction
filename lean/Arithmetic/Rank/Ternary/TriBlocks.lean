import Arithmetic.Rank.Ternary.TriFrame
import Arithmetic.Rank.Profiles.RootProjection

/-!
# Block equations of a rank-3N fitting

The only fixed frame labels used by the arithmetic gadgets are P, R and C.
The two products at every forbidden pair are recorded separately.
-/

namespace RankGap.Ternary

open Module Transfer Decoder Label Vertex

noncomputable section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

structure Block (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  l : Axis → End K V
  c : Axis → End K V
  diag : l 0 * c 0 + l 1 * c 1 + l 2 * c 2 = 1

namespace Block

variable (u v : Block K V) (s : Split K V)

def dot := u.l 0 * v.c 0 + u.l 1 * v.c 1 + u.l 2 * v.c 2

def apart := u.dot v = 0 ∧ v.dot u = 0

def blank (i : Axis) := u.l i = 0 ∧ u.c i = 0

def C (i j : Axis) := u.l i = u.l j * s.p ∧ u.c i = s.q * u.c j

def R (i j : Axis) := u.l i = -(u.l j * s.q) ∧ u.c i = -(s.p * u.c j)

end Block

namespace Coordinates

variable {F : RawFrame K V W} (O : Coordinates F)

def left (x : Vertex K V W) (i : Axis) := x.L ∘ₗ (O.e i).Q
def right (x : Vertex K V W) (i : Axis) := (O.e i).L ∘ₗ x.Q

theorem product (x y : Vertex K V W) :
    O.left x 0 * O.right y 0 + O.left x 1 * O.right y 1 + O.left x 2 * O.right y 2 =
      x.L ∘ₗ y.Q := by
  have e := congrArg (fun f => x.L ∘ₗ f ∘ₗ y.Q) O.total
  dsimp only at e
  rw [LinearMap.add_comp,LinearMap.add_comp,LinearMap.comp_add,LinearMap.comp_add] at e
  exact e

def atVertex (x : Vertex K V W) : Block K V where
  l := O.left x
  c := O.right x
  diag := by rw [O.product]; exact LinearMap.ext x.diag

theorem disjoint {x y : Vertex K V W} (h : x.apart y) :
    (O.atVertex x).apart (O.atVertex y) := by
  unfold Block.apart Block.dot
  simp only [atVertex,O.product]
  exact ⟨LinearMap.ext h.1,LinearMap.ext h.2⟩

theorem at_P {x : Vertex K V W} {i : Axis} (h : (F.v (p i)).apart x) :
    (O.atVertex x).blank i := by
  have g := agree_apart (O.agree i) h
  exact ⟨LinearMap.ext g.2,LinearMap.ext g.1⟩

theorem zero_corner {a x : Vertex K V W} (h : a.apart x) (i : Axis) :
    x.L ∘ₗ a.P ∘ₗ (O.e i).Q = 0 ∧ (O.e i).L ∘ₗ a.P ∘ₗ x.Q = 0 := by
  constructor
  · apply LinearMap.ext
    intro v
    exact h.2 _
  · apply LinearMap.ext
    intro v
    simp only [Vertex.P,LinearMap.comp_apply,h.1 _,map_zero,LinearMap.zero_apply]

theorem at_C {x : Vertex K V W} {i j : Axis} (ne : i ≠ j)
    (h : (F.v (c i j)).apart x) :
    (O.atVertex x).C O.s i j := by
  obtain ⟨a,b⟩ := O.zero_corner h i
  rw [O.C i j ne] at a b
  have off := O.off i j ne
  have back := O.off j i (Ne.symm ne)
  constructor
  · apply sub_eq_zero.mp
    refine Eq.trans ?_ a
    apply LinearMap.ext
    intro v
    simp [atVertex,left,Vertex.P,cross,Vertex.diag,back _]
  · apply sub_eq_zero.mp
    refine Eq.trans ?_ b
    apply LinearMap.ext
    intro v
    simp [atVertex,right,Vertex.P,cross,Vertex.diag,off _]

theorem at_R {x : Vertex K V W} {i j : Axis} (ne : i ≠ j)
    (h : (F.v (r i j)).apart x) :
    (O.atVertex x).R O.s i j := by
  obtain ⟨a,b⟩ := O.zero_corner h i
  rw [O.R i j ne] at a b
  have off := O.off i j ne
  have back := O.off j i (Ne.symm ne)
  constructor
  · apply eq_neg_of_add_eq_zero_left
    refine Eq.trans ?_ a
    apply LinearMap.ext
    intro v
    simp [atVertex,left,Vertex.P,cross,Vertex.diag,back _]
  · apply eq_neg_of_add_eq_zero_left
    refine Eq.trans ?_ b
    apply LinearMap.ext
    intro v
    simp [atVertex,right,Vertex.P,cross,Vertex.diag,off _]

end Coordinates
end
end RankGap.Ternary
