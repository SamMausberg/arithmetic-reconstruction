import Lean

/-!
A kernel-verified replay format for binary resolution. Positive and negative parts
of each clause are encoded by the bits of two natural numbers. The untrusted
trace tells the elaborator how to assemble an ordinary Lean proof of False.
-/

namespace Rota.Resolution

def bit (i : Nat) : Nat := 1 <<< i

@[simp] theorem test (i j : Nat) : (bit i).testBit j = decide (i = j) := by
  unfold bit
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def Clause (v : Nat → Prop) (p n : Nat) : Prop :=
  (∀ i, p.testBit i = true → ¬v i) → (∀ i, n.testBit i = true → v i) → False

theorem finish (v : Nat → Prop) (h : Clause v 0 0) : False :=
  h (by simp) (by simp)

theorem step (v : Nat → Prop) (pa na pb nb i : Nat)
    (ha : Clause v pa na) (hb : Clause v pb nb) :
    Clause v ((pa ^^^ bit i) ||| pb) (na ||| (nb ^^^ bit i)) := by
  intro hp hn
  by_cases h : v i
  · apply hb
    · intro j hj
      apply hp
      simp [Nat.testBit_or, hj]
    · intro j hj
      by_cases he : j = i
      · exact he.symm ▸ h
      · apply hn
        simp [Nat.testBit_or, Nat.testBit_xor, hj, Ne.symm he]
  · apply ha
    · intro j hj
      by_cases he : j = i
      · exact he.symm ▸ h
      · apply hp
        simp [Nat.testBit_or, Nat.testBit_xor, hj, Ne.symm he]
    · intro j hj
      apply hn
      simp [Nat.testBit_or, hj]

theorem single {v : Nat → Prop} {i : Nat} (h : v i) : Clause v (bit i) 0 := by
  intro hp _
  exact hp i (by simp [bit]) h

theorem neg {v : Nat → Prop} {i : Nat} (h : ¬v i) : Clause v 0 (bit i) := by
  intro _ hn
  exact h (hn i (by simp [bit]))

open Lean Elab Tactic Meta
structure Item where
  p : Nat
  n : Nat
  h : Expr
  deriving Inhabited

/--
`kernel_resolution V using [fact₀, fact₁, …] from "example.res"` proves False.

Each fact takes zero or more explicit natural numbers and produces a clause
about the assignment V. The trace begins with input clauses, using one-based
signed DIMACS literals. A positive first field k+1 refers to fact k, followed
by arguments, the delimiter −1, then signed literals. A zero first field is a
resolution step 0 A B i, with zero-based indices for the two earlier clauses
and a one-based variable number i occurring positively in A and negatively in B.
All arithmetic in the proof is checked by kernel definitional equality.
-/
elab "kernel_resolution " v:term " using " "[" facts:term,* "]" " from " file:str : tactic => withMainContext do
  let valuation ← instantiateMVars (← Term.elabTerm v none)
  let facts ← facts.getElems.mapM fun t => do instantiateMVars (← Term.elabTerm t none)
  let data ← IO.FS.readFile file.getString
  -- Splitting the proof DAG at a selection of shared nodes keeps the
  -- kernel terms shallow. Each cut is checked as an ordinary auxiliary theorem.
  let mut proof : Array Item := #[]
  let mut depths : Array Nat := #[]
  let lines := data.splitOn "\n"
  let mut links := Array.replicate lines.length 0
  for l in lines do
    if l.startsWith "0 " then
      let f := (l.splitOn " ").toArray
      for j in [1:3] do
        let k := f[j]!.toNat!
        links := links.modify k (·+1)
  for line in lines do
    if line.isEmpty then continue
    let fields := (line.splitOn " ").toArray
    let first := fields[0]!.toNat!
    if first == 0 then
      let a := proof[fields[1]!.toNat!]!
      let b := proof[fields[2]!.toNat!]!
      let i := fields[3]!.toNat!
      let h := mkAppN (mkConst ``step)
        #[valuation, mkRawNatLit a.p, mkRawNatLit a.n, mkRawNatLit b.p, mkRawNatLit b.n,
          mkRawNatLit i, a.h, b.h]
      let dep := max depths[fields[1]!.toNat!]! depths[fields[2]!.toNat!]! + 1
      let p := (a.p ^^^ bit i) ||| b.p
      let n := a.n ||| (b.n ^^^ bit i)
      if dep >= 100 || (dep >= 3 && links[proof.size]! >= 2) then
        let typ := mkApp3 (mkConst ``Clause) valuation (mkRawNatLit p) (mkRawNatLit n)
        let h ← mkAuxTheorem typ h (cache := false)
        proof := proof.push ⟨p,n,h⟩
        depths := depths.push 0
      else
        proof := proof.push ⟨p,n,h⟩
        depths := depths.push dep
    else
      let mut h := facts[first - 1]!
      let mut p := 0
      let mut n := 0
      let mut args := true
      for j in [1:fields.size] do
        let x := fields[j]!
        if args then
          if x == "-1" then
            args := false
          else
            h := mkApp h (mkRawNatLit x.toNat!)
        else
          if x.startsWith "-" then
            n := n ||| bit (x.drop 1).toNat!
          else
            p := p ||| bit x.toNat!
      let typ := mkApp3 (mkConst ``Clause) valuation (mkRawNatLit p) (mkRawNatLit n)
      h ← mkAuxTheorem typ h (cache := false)
      proof := proof.push ⟨p,n,h⟩
      depths := depths.push 0
  let mvar ← getMainGoal
  let h := mkApp2 (mkConst ``finish) valuation proof.back!.h
  mvar.assign h
  replaceMainGoal []

end Rota.Resolution
