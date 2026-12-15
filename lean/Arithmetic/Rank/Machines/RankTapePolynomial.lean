import Arithmetic.Rank.Machines.RankTapeExact
import Arithmetic.Rank.Fields.RankPrimePolynomial
import Arithmetic.Rank.Profiles.NCBlockSyntax

/-!
The seven additional variables are governed by sixteen identities.
All entries are polynomials over the integers.
-/
namespace RankUniversal.Tape.Polynomial
open NCPoly Module
open Calendar.Polynomial (Letter decode encode)
noncomputable section

abbrev Name (ι : Type*) := Letter ι ⊕ Port
abbrev Tests := Port ⊕ Port ⊕ Bool

variable {ι K W : Type*} [Field K] [AddCommGroup W] [Module K W]
  (p : Writer ι)

def tests {R : Type*} [OfNat R 0] [OfNat R 1] [Add R] [Sub R] [Mul R]
    (X : Letter ι → R) (u : Pointers R) : Tests → R
  | .inl i => u.get i * X .P - Pointers.init.get i * X .P
  | .inr (.inl i) => u.get i * X .J₀ -
      (u.route (X .U₀) (X .J₀) (X .Q) (1-X (.B p.publish)) (1-X (.B p.put))
        (1-X (.B p.digit))).get i
  | .inr (.inr b) =>
      let A := X (if b then .R₀₁ else .R₀₀)
      u.bit * (u.out * A) - u.out * A

def extra : Tests → Expr (Name ι) :=
  tests p (fun i => Expr.var (.inl i)) (Pointers.load (fun i => Expr.var (.inr i)))

def front {R : Type*} (X : Name ι → R) : Letter ι → R := X ∘ Sum.inl
def back {R : Type*} (X : Name ι → R) := Pointers.load (X ∘ Sum.inr)

theorem eval_extra {R : Type*} [Ring R] (X : Name ι → R) (i : Tests) :
    eval X (extra p i) = tests p (front X) (back X) i := by
  rcases i with i|i|b
  · cases i <;> simp [extra,tests,Pointers.init,Pointers.get,front,back,Pointers.load]
  · cases i <;>
      simp [extra,tests,Pointers.route,Pointers.mux,Pointers.get,front,back,Pointers.load]
  · simp [extra,tests,front,back,Pointers.load]

variable (X : Name ι → End K W)

theorem u_front :
    left (decode p.schedule (front X)) = front X .U₀ := by
  apply LinearMap.ext
  intro x
  change front X .U₀ x + front X .U₁ 0 = _
  rw [map_zero,add_zero]

def decoded : Core (decode p.schedule (front X)) where
  u := back X
  E := common (extra p) X
  init x hx i := by
    have h := mem_common.mp hx (.inl i)
    rw [eval_extra,tests,LinearMap.sub_apply,sub_eq_zero] at h
    exact h
  step x hx i := by
    have h := mem_common.mp hx (.inr (.inl i))
    rw [eval_extra,tests,LinearMap.sub_apply,sub_eq_zero] at h
    rw [route,u_front]
    exact h

theorem reads : (decoded p X).Reads := by
  intro x hx y hy
  have h₁ := mem_common.mp (show x ∈ common (extra p) X from hx) (.inr (.inr false))
  have h₂ := mem_common.mp (show y ∈ common (extra p) X from hy) (.inr (.inr true))
  simp only [eval_extra,tests,Bool.false_eq_true,if_false,if_true,LinearMap.sub_apply,
    End.mul_apply,sub_eq_zero] at h₁ h₂
  let z := front X .R₀₀ x + front X .R₀₁ y
  change (back X).bit ((back X).out z) = (back X).out z
  unfold z
  rw [map_add,map_add,h₁,h₂]

variable {p} {s : Calendar.System p.schedule K W} (c : Core s)

def encoded : Name ι → End K W := Sum.elim (encode s) c.u.get

theorem encoded_front : front (encoded c) = encode s := rfl

theorem encoded_back : back (encoded c) = c.u := rfl

theorem encoded_good (h : c.Reads) : c.E ≤ common (extra p) (encoded c) := by
  intro x hx
  rw [mem_common]
  intro i
  rw [eval_extra,encoded_front,encoded_back]
  rcases i with i|i|b
  · rw [tests,LinearMap.sub_apply,sub_eq_zero]
    exact c.init x hx i
  · rw [tests,LinearMap.sub_apply,sub_eq_zero]
    exact c.step x hx i
  · rw [tests,LinearMap.sub_apply,sub_eq_zero]
    cases b
    · exact h x hx 0 c.E.zero_mem
    · exact h 0 c.E.zero_mem x hx

end
end RankUniversal.Tape.Polynomial
