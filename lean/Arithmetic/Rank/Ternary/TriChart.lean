import Arithmetic.Rank.Ternary.TriAxis
import Arithmetic.Rank.Ternary.TriValues

/-!
# Approximate row and column equations from a chart

Although the three axes need not span the ambient space, the error
of every product on passing to the chart is at most the missing rank.
The projections at the three anchors themselves are unchanged.
-/

namespace RankGap.Ternary.Stable

open Module Transfer Decoder Label Vertex

noncomputable section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ}

structure Cell (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (d : ℕ) where
  l : Axis → End K V
  c : Axis → End K V
  diag : Near (l 0 * c 0 + l 1 * c 1 + l 2 * c 2) 1 d

namespace Cell

variable (u v : Cell K V d) (s : Split K V)

def dot := u.l 0 * v.c 0 + u.l 1 * v.c 1 + u.l 2 * v.c 2

def apart := Near (u.dot v) 0 d ∧ Near (v.dot u) 0 d

def blank (i : Axis) := u.l i = 0 ∧ u.c i = 0

def C (i j : Axis) := Near (u.l i) (u.l j * s.p) d ∧ Near (u.c i) (s.q * u.c j) d

def R (i j : Axis) := Near (u.l i) (-(u.l j * s.q)) d ∧ Near (u.c i) (-(s.p * u.c j)) d

end Cell

namespace Chart

variable {F : RawFrame K V W} (O : Chart F d)

def left (x : Vertex K V W) (i : Axis) := x.L ∘ₗ (O.e i).Q
def right (x : Vertex K V W) (i : Axis) := (O.e i).L ∘ₗ x.Q

variable [FiniteDimensional K W]

theorem product (x y : Vertex K V W) :
    Near (O.left x 0 * O.right y 0 + O.left x 1 * O.right y 1 + O.left x 2 * O.right y 2)
      (x.L ∘ₗ y.Q) d := by
  have h := (O.total.pre y.Q).post x.L
  rw [LinearMap.add_comp,LinearMap.add_comp,LinearMap.comp_add,LinearMap.comp_add] at h
  exact h

def cell (x : Vertex K V W) : Cell K V d where
  l := O.left x
  c := O.right x
  diag := by
    have h := O.product x x
    rwa [show x.L ∘ₗ x.Q = 1 from LinearMap.ext x.diag] at h

theorem disjoint {x y : Vertex K V W} (h : x.apart y) :
    (O.cell x).apart (O.cell y) := by
  have a := O.product x y
  have b := O.product y x
  rw [show x.L ∘ₗ y.Q = 0 from LinearMap.ext h.1] at a
  rw [show y.L ∘ₗ x.Q = 0 from LinearMap.ext h.2] at b
  exact ⟨a,b⟩

theorem at_P {x : Vertex K V W} {i : Axis} (h : (F.v (p i)).apart x) :
    (O.cell x).blank i := by
  have g := agree_apart (O.agree i) h
  exact ⟨LinearMap.ext g.2,LinearMap.ext g.1⟩

variable [FiniteDimensional K V]

theorem at_C {x : Vertex K V W} {i j : Axis} (ne : i ≠ j)
    (h : (F.v (c i j)).apart x) : (O.cell x).C O.s i j := by
  obtain ⟨a,b⟩ := Oriented.compress_zero _ _ (O.C i j ne) h (O.e i)
  have off := O.off i j ne
  have back := O.off j i (Ne.symm ne)
  constructor
  · unfold Near
    refine le_of_eq_of_le (congrArg rk ?_) b
    apply LinearMap.ext
    intro v
    simp [cell,left,Vertex.P,cross,Vertex.diag,back _]
  · unfold Near
    refine le_of_eq_of_le (congrArg rk ?_) a
    apply LinearMap.ext
    intro v
    simp [cell,right,Vertex.P,cross,Vertex.diag,off _]

theorem at_R {x : Vertex K V W} {i j : Axis} (ne : i ≠ j)
    (h : (F.v (r i j)).apart x) : (O.cell x).R O.s i j := by
  obtain ⟨a,b⟩ := Oriented.compress_zero _ _ (O.R i j ne) h (O.e i)
  have off := O.off i j ne
  have back := O.off j i (Ne.symm ne)
  constructor
  · unfold Near
    refine le_of_eq_of_le (congrArg rk ?_) b
    apply LinearMap.ext
    intro v
    simp [cell,left,Vertex.P,cross,Vertex.diag,back _]
  · unfold Near
    refine le_of_eq_of_le (congrArg rk ?_) a
    apply LinearMap.ext
    intro v
    simp [cell,right,Vertex.P,cross,Vertex.diag,off _]

end Chart
end
end RankGap.Ternary.Stable
