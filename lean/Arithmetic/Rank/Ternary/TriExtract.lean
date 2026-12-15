import Arithmetic.Rank.Ternary.TriTests
import Arithmetic.Rank.Ternary.TriRank

/-!
# Uniform quantitative extraction at three coordinates

Every fitting of rank 3N+d produces N-dimensional matrices for all
letters with rank error at most 9,140,000 d at every gate. This estimate
is independent of circuit size, field and block dimension. Conversely,
errors individually of rank at most d give a fitting of rank at most
3N+d, by the common spare space construction in TriRank.
-/

namespace RankGap.Ternary.Stable

open Module Transfer Decoder Node

noncomputable section

variable {Γ E K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {D : Circuit Γ E} {v : Node Γ E → Vertex K V W}
    {d N : ℕ}

section Coordinates

variable [FiniteDimensional K W] (h : Fitting D v) (O : Chart h.frame d)

theorem blank {i : Axis} {n : Node Γ E} (b : Ban D (fp i) n) :
    (O.cell (v n)).blank i := O.at_P (h b)

def token : Atom Γ → Value O.s
  | .zero => Value.zero O.s
  | .one => Value.one O.s
  | .var x => (O.cell (v (.master (.var x)))).read O.s

def decode (x : Γ) := (token h O (.var x)).out

theorem atom (x : Atom Γ) : x.eval (decode h O) = (token h O x).out := by
  cases x with
  | zero => rw [Atom.eval,token,Value.zero_out]
  | one => rw [Atom.eval,token,Value.one_out]
  | var _ => rfl

variable [FiniteDimensional K V]

theorem C {i j : Axis} {n : Node Γ E} (ne : i ≠ j) (b : Ban D (fc i j) n) :
    (O.cell (v n)).C O.s i j := O.at_C ne (h b)

theorem R {i j : Axis} {n : Node Γ E} (ne : i ≠ j) (b : Ban D (fr i j) n) :
    (O.cell (v n)).R O.s i j := O.at_R ne (h b)

theorem source (x : Atom Γ) :
    (O.cell (v (.master x))).Row (token h O x) (token h O x) (7*d) (5*d) := by
  have m : (O.cell (v (.master x))).Master O.s :=
    ⟨C h O (by decide) (.equal12 x),C h O (by decide) (.equal21 x)⟩
  cases x with
  | zero => exact m.zero (blank h O .pinZero)
  | one => exact m.one (C h O (by decide) .pinOne)
  | var _ => exact m.row

theorem support (x : Atom Γ) :
    Near (O.s.p * (token h O x).pos) (token h O x).pos (17*d) ∧
    Near ((token h O x).neg * O.s.q) (token h O x).neg (17*d) :=
  Cell.support (i:=2) (j:=1) (.inr ⟨rfl,rfl⟩) (blank h O (.blank1 x))
    (C h O (by decide) (.free1 x)) (source h O x) (O.disjoint (h (.read1 x)))

theorem read {a : Node Γ E} {x y : Atom Γ}
    (b : Ban D a (.reader1 x)) (c : Ban D a (.reader2 y)) :
    (O.cell (v a)).Row (token h O x) (token h O y) (17*d) (69*d) :=
  Cell.read_both (source h O x) (source h O y)
    (blank h O (.blank1 x)) (C h O (by decide) (.free1 x)) (O.disjoint (h (.read1 x)))
    (blank h O (.blank2 y)) (C h O (by decide) (.free2 y)) (O.disjoint (h (.read2 y)))
    (O.disjoint (h b)) (O.disjoint (h c))

theorem decode_approx : Approx D (decode h O) (914*d) := by
  intro i
  have m := read h O (.main1 i) (.main2 i)
  have t := read h O (.cal1 i) (.cal2 i)
  have ctrl := O.disjoint (h (.calibrate i))
  have edge := O.disjoint (h (.check i))
  cases tag : (D i).op with
  | add =>
    simp only [Gate.first,Gate.second,Gate.calFirst,Gate.calSecond,tag,token] at t m
    obtain ⟨p,q⟩ := support h O (D i).y
    have e := Cell.add_test t ctrl
      (R h O (i:=2) (j:=1) (by decide) (.plus i tag)) m edge p q
    rw [Gate.residual,tag,atom h O,atom h O,atom h O]
    exact e.bound
  | mul =>
    simp only [Gate.first,Gate.second,Gate.calFirst,Gate.calSecond,tag,token] at t m
    have e := Cell.mul_test t ctrl (blank h O (i:=0) (.timesBlank i tag))
      (C h O (i:=0) (j:=2) (by decide) (.timesFree i tag)) m edge
    rw [Gate.residual,tag,atom h O,atom h O,atom h O]
    exact e.symm.mono (by omega)

end Coordinates

def cost : ℕ := 9140000

theorem assignment [FiniteDimensional K V] [FiniteDimensional K W] (h : Fitting D v)
    (hd : finrank K W = 3 * finrank K V + d) :
    ∃ X : Γ → End K V, Approx D X (cost*d) := by
  obtain ⟨O⟩ := chart h.frame hd
  refine ⟨decode h O,?_⟩
  rw [show cost*d = 914*(10000*d) by unfold cost; omega]
  exact decode_approx h O

theorem recover [Fintype Γ] [Fintype E] (D : Circuit Γ E)
    (hr : 3*N+d ∈ Graph922.rankSet K (graph D) N) :
    ∃ X : Γ → End K (Fin N → K), Approx D X (cost*d) := by
  obtain ⟨M,fit,eq⟩ := hr
  exact assignment (fits_iff.mp (factor_matches M fit))
    (by rw [factor_size,finrank_pi,Fintype.card_fin,eq])

end
end RankGap.Ternary.Stable
