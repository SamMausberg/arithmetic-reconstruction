import Arithmetic.Rank.Profiles.NCGates

/-!
# Names for finite lists of signed quadratic equations

Only the variable names, named output variables, named equations
and a recovery overhead enter the graph compiler. Duplicate listings
are allowed. Incomplete input still has a total graph output, but
the correctness theorem uses a faithful encoding.
-/

namespace RankUniversal.Graphs

open NCPoly

abbrev GateTerm := Bool × Option ℕ × Option ℕ
abbrev GateData := List ℕ × List (ℕ × ℕ) × List (ℕ × List GateTerm) × ℕ

variable {Γ E σ : Type*}

def termCode (f : Γ → ℕ) (t : NCPoly.Term Γ) : GateTerm :=
  (t.negative,t.left.map f,t.right.map f)

structure Encodes (C : GateData) (P : Gates Γ E σ) where
  varName : Γ → ℕ
  eqName : E → ℕ
  outName : σ → ℕ
  var_inj : Function.Injective varName
  eq_inj : Function.Injective eqName
  out_inj : Function.Injective outName
  inputs : ∀ z, z ∈ C.1 ↔ ∃ g, varName g = z
  outputs : ∀ z, z ∈ C.2.1 ↔ ∃ i, (outName i,varName (P.output i)) = z
  equations : ∀ z, z ∈ C.2.2.1 ↔ ∃ a,
    (eqName a,(P.equation a).map (termCode varName)) = z

end RankUniversal.Graphs
