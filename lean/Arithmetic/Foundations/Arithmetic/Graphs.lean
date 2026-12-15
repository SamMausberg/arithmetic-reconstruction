import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

/- Elementwise forms of two lattice operations on graphs, in three
   copies of an additive group. The fourth summand is unused. -/
namespace Graphs
variable {A : Type*} [AddCommGroup A]

def Chain (f g : A →+ A) (x y z : A) : Prop :=
  ∃ u v : A, x = u ∧ (0 : A) = -f u + v ∧ z = -g v ∧ y = 0

def Plus (f g : A →+ A) (x y z : A) : Prop :=
  ∃ u v w : A, v = -f u ∧ w = -g u ∧
    ∃ t : A, x = u ∧ y = v + t ∧ z = w + -t ∧ z = 0

theorem composeGraphs (f g : A →+ A) (x y z : A) :
    Chain f g x y z ↔ y = 0 ∧ z = -g (f x) := by
  constructor
  · rintro ⟨u,v,rfl,hv,rfl,rfl⟩
    have h : v = f x := by
      calc
        v = f x + (-f x + v) := by abel
        _ = f x := by rw [← hv,add_zero]
    exact ⟨rfl, by rw [h]⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨x,f x,rfl,by abel,rfl,rfl⟩

theorem addGraphs (f g : A →+ A) (x y z : A) :
    Plus f g x y z ↔ y = -(f x + g x) ∧ z = 0 := by
  constructor
  · rintro ⟨u,v,w,rfl,rfl,t,rfl,rfl,hz,rfl⟩
    have h : t = -g x := by
      calc
        t = 0 + t := by abel
        _ = -g x := by rw [hz]; abel
    exact ⟨by rw [h]; abel,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨x,-f x,-g x,rfl,rfl,-g x,rfl,by abel,by abel,rfl⟩

end Graphs
