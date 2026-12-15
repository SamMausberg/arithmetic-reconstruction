import Arithmetic.Rank.Ternary.TriGraph

/-!
# Exact arithmetic recovered from a fitting of the three-axis graph

No assumption of commutativity among the assigned operators is used.
-/
namespace RankGap.Ternary.Fitting

open Module Transfer Decoder Node

noncomputable section

variable {Γ E K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {D : Circuit Γ E} {v : Node Γ E → Vertex K V W}
    (h : Fitting D v)

def frame : RawFrame K V W :=
  Graph922.raw (fun l => v (.fixed l)) (fun i j b => (h (.frame i j b)).1)

variable (O : Coordinates h.frame)

theorem blank {i : Axis} {n : Node Γ E} (b : Ban D (fp i) n) :
    (O.atVertex (v n)).blank i := O.at_P (h b)

theorem C {i j : Axis} {n : Node Γ E} (ne : i ≠ j) (b : Ban D (fc i j) n) :
    (O.atVertex (v n)).C O.s i j := O.at_C ne (h b)

theorem R {i j : Axis} {n : Node Γ E} (ne : i ≠ j) (b : Ban D (fr i j) n) :
    (O.atVertex (v n)).R O.s i j := O.at_R ne (h b)

theorem master (x : Atom Γ) : (O.atVertex (v (.master x))).Master O.s :=
  ⟨h.C O (by decide) (.equal12 x),h.C O (by decide) (.equal21 x)⟩

def value (x : Atom Γ) : Value O.s := (h.master O x).read

theorem value_zero : h.value O .zero = Value.zero O.s :=
  (h.master O .zero).read_zero (h.blank O .pinZero)

variable [FiniteDimensional K V]

theorem value_one : h.value O .one = Value.one O.s :=
  (h.master O .one).read_one (h.C O (by decide) .pinOne)

theorem support (x : Atom Γ) :
    O.s.p * (h.value O x).pos = (h.value O x).pos ∧
    (h.value O x).neg * O.s.q = (h.value O x).neg :=
  Block.read_support (i:=2) (j:=1) (.inr ⟨rfl,rfl⟩) (h.blank O (.blank1 x))
    (h.C O (by decide) (.free1 x)) (h.master O x).represents (O.disjoint (h (.read1 x)))

theorem read {a : Node Γ E} {x y : Atom Γ}
    (b : Ban D a (.reader1 x)) (c : Ban D a (.reader2 y)) :
    (O.atVertex (v a)).Row (h.value O x) (h.value O y) :=
  Block.read_both (h.master O x).represents (h.master O y).represents
    (h.blank O (.blank1 x)) (h.C O (by decide) (.free1 x)) (O.disjoint (h (.read1 x)))
    (h.blank O (.blank2 y)) (h.C O (by decide) (.free2 y)) (O.disjoint (h (.read2 y)))
    (O.disjoint (h b)) (O.disjoint (h c))

def decode (x : Γ) := (h.value O (.var x)).out

theorem on_atom (x : Atom Γ) : x.eval (h.decode O) = (h.value O x).out := by
  cases x with
  | zero => rw [Atom.eval,h.value_zero,Value.zero_out]
  | one => rw [Atom.eval,h.value_one,Value.one_out]
  | var _ => rfl

theorem decode_sat : Sat D (h.decode O) := by
  intro i
  have m := h.read O (.main1 i) (.main2 i)
  have t := h.read O (.cal1 i) (.cal2 i)
  have ctrl := O.disjoint (h (.calibrate i))
  have edge := O.disjoint (h (.check i))
  cases tag : (D i).op with
  | add =>
    simp only [Gate.first,Gate.second,Gate.calFirst,Gate.calSecond,tag,h.value_zero] at t m
    obtain ⟨p,q⟩ := h.support O (D i).y
    have e := Block.add_test t ctrl
      (h.R O (i:=2) (j:=1) (by decide) (.plus i tag)) m edge p q
    rw [Gate.residual,tag,h.on_atom,h.on_atom,h.on_atom,e,sub_self]
  | mul =>
    simp only [Gate.first,Gate.second,Gate.calFirst,Gate.calSecond,tag,h.value_one] at t m
    have e := Block.mul_test t ctrl (h.blank O (i:=0) (.timesBlank i tag))
      (h.C O (i:=0) (j:=2) (by decide) (.timesFree i tag)) m edge
    rw [Gate.residual,tag,h.on_atom,h.on_atom,h.on_atom,e,sub_self]

variable [FiniteDimensional K W]
include h

omit [FiniteDimensional K V] in
theorem lower : 3 * finrank K V ≤ finrank K W := by
  have t : (v (fp 0)).triple (v (fp 1)) (v (fp 2)) :=
    ⟨⟨h.frame.pp 0 1 (by decide),h.frame.pp 1 0 (by decide)⟩,
      ⟨h.frame.pp 0 2 (by decide),h.frame.pp 2 0 (by decide)⟩,
      h.frame.pp 1 2 (by decide),h.frame.pp 2 1 (by decide)⟩
  exact (triple_id_rank t).2.symm.le.trans (rk_codomain _)

theorem solution (hd : finrank K W = 3 * finrank K V) : ∃ X : Γ → End K V, Sat D X := by
  obtain ⟨O⟩ := coordinates h.frame hd
  exact ⟨h.decode O,h.decode_sat O⟩

end
end RankGap.Ternary.Fitting
