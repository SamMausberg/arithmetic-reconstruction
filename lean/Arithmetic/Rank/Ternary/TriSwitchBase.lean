import Arithmetic.Rank.Ternary.TriShift

/-!
# A gate forcing zero exactly but accepting identity with one spare

The variables U and J hold the two common products TA=DT and CD=DC.
The variable H is CA-AC. If all gates hold exactly in finite dimension
then H=0. Conversely one can choose H to be an alternating signed shift,
missing at most one dimension in each gate.
-/

namespace RankGap.Ternary.Switch

open Module Transfer

inductive Var
  | A | C | T | S | B | D | U | J | W | X | H
  deriving Fintype, DecidableEq, Repr

inductive Test
  | square | left | right | invert | comm1 | comm2 | ca | ac | subtract | out
  deriving Fintype, DecidableEq, Repr

variable {Γ K V R : Type*} [Field K] [AddCommGroup V] [Module K V]

def gates (ι : Var → Γ) (z : Atom Γ) : Circuit Γ Test
  | .square   => ⟨.mul, .var (ι .A), .var (ι .A), .var (ι .D)⟩
  | .left     => ⟨.mul, .var (ι .T), .var (ι .A), .var (ι .U)⟩
  | .right    => ⟨.mul, .var (ι .D), .var (ι .T), .var (ι .U)⟩
  | .invert   => ⟨.mul, .var (ι .S), .var (ι .T), .one⟩
  | .comm1    => ⟨.mul, .var (ι .C), .var (ι .D), .var (ι .J)⟩
  | .comm2    => ⟨.mul, .var (ι .D), .var (ι .C), .var (ι .J)⟩
  | .ca       => ⟨.mul, .var (ι .C), .var (ι .A), .var (ι .W)⟩
  | .ac       => ⟨.mul, .var (ι .A), .var (ι .C), .var (ι .X)⟩
  | .subtract => ⟨.add, .var (ι .H), .var (ι .X), .var (ι .W)⟩
  | .out      => ⟨.mul, .var (ι .H), .var (ι .B), z⟩

theorem force_zero [FiniteDimensional K V] (ι : Var → Γ) (z : Atom Γ)
    (Y : Γ → End K V) (h : Sat (gates ι z) Y) : z.eval Y = 0 := by
  have d : Y (ι .D) = Y (ι .A) * Y (ι .A) := sub_eq_zero.mp (h .square)
  have u : Y (ι .U) = Y (ι .T) * Y (ι .A) := sub_eq_zero.mp (h .left)
  have u' : Y (ι .U) = Y (ι .D) * Y (ι .T) := sub_eq_zero.mp (h .right)
  have st : Y (ι .S) * Y (ι .T) = 1 := (sub_eq_zero.mp (h .invert)).symm
  have j : Y (ι .J) = Y (ι .C) * Y (ι .D) := sub_eq_zero.mp (h .comm1)
  have j' : Y (ι .J) = Y (ι .D) * Y (ι .C) := sub_eq_zero.mp (h .comm2)
  have w : Y (ι .W) = Y (ι .C) * Y (ι .A) := sub_eq_zero.mp (h .ca)
  have x : Y (ι .X) = Y (ι .A) * Y (ι .C) := sub_eq_zero.mp (h .ac)
  have sub : Y (ι .H) + Y (ι .X) = Y (ι .W) := sub_eq_zero.mp (h .subtract)
  have out : z.eval Y = Y (ι .H) * Y (ι .B) := sub_eq_zero.mp (h .out)
  have eq := commutes_of_commutes_square K (Y (ι .A)) (Y (ι .C)) (Y (ι .T)) (Y (ι .S))
    (by rw [← d,← u,← u']) st (LinearMap.mul_eq_one_comm.mp st) (by rw [← d,← j,← j'])
  rw [w,eq,← x] at sub
  have hz := add_right_cancel (sub.trans (zero_add (Y (ι .X))).symm)
  rw [out,hz,zero_mul]

def disabled [Ring R] : Var → R
  | .S | .T => 1
  | _ => 0

theorem allow_zero [Ring R] {ι : Var → Γ} {z : Atom Γ} {Y : Γ → R}
    (h : ∀ i, Y (ι i) = disabled i) (e : z.eval Y = 0) : Sat (gates ι z) Y := by
  unfold Atom.eval at e
  intro i
  cases i <;> simp [gates,Gate.residual,Atom.eval,h,disabled,e]

noncomputable section

def enabled (K : Type*) [Field K] (N : ℕ) : Var → End K (Shift.Vec K N)
  | .A => Shift.A K N
  | .C => Shift.C K N
  | .T => Shift.T K N
  | .S => Shift.S K N
  | .B => Shift.B K N
  | .D => Shift.A K N * Shift.A K N
  | .U => Shift.T K N * Shift.A K N
  | .J => Shift.C K N * (Shift.A K N * Shift.A K N)
  | .W => Shift.C K N * Shift.A K N
  | .X => Shift.A K N * Shift.C K N
  | .H => Shift.C K N * Shift.A K N - Shift.A K N * Shift.C K N

theorem allow_one {N : ℕ} (hN : 0 < N)
    {ι : Var → Γ} {z : Atom Γ} {Y : Γ → End K (Shift.Vec K N)}
    (h : ∀ i, Y (ι i) = enabled K N i) (e : z.eval Y = 1) :
    Approx (gates ι z) Y 1 := by
  unfold Atom.eval at e
  intro i
  cases i with
  | right =>
    simp only [gates,Gate.residual,Atom.eval,h,enabled]
    exact Shift.TA K N hN
  | out =>
    simp only [gates,Gate.residual,Atom.eval,h,enabled,e]
    exact (Shift.commutator K N hN).symm
  | square | left | invert | comm1 | comm2 | ca | ac | subtract =>
    simp [gates,Gate.residual,Atom.eval,h,enabled,Shift.ST,Shift.C_sq]

end
end RankGap.Ternary.Switch
