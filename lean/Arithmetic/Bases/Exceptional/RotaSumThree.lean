import Arithmetic.Bases.Exceptional.RotaSumWitness
import Arithmetic.Bases.Prefix.DeltaThree
import Arithmetic.Bases.RankFour.MatroidFour
import Arithmetic.Bases.Prefix.DeltaRankFive
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Three exceptional bases in all ranks. -/
noncomputable section
open Set
namespace Rota.Delta
variable {α : Type*}

lemma range_two (x y : α) : range ![x,y] = {x,y} := by
  ext z
  simp [eq_comm]
  tauto

lemma range_three (x y z : α) : range ![x,y,z] = {x,y,z} := by
  ext b
  simp [eq_comm]
  tauto

lemma range_slot_two {L : Type*} (x y : L → α) (i : L) :
    range (fun a => ![x,y] a i) = {x i,y i} := by
  rw [← range_two]
  exact congrArg range (by funext a; fin_cases a <;> rfl)

lemma range_slot_three {L : Type*} (x y z : L → α) (i : L) :
    range (fun a => ![x,y,z] a i) = {x i,y i,z i} := by
  rw [← range_three]
  exact congrArg range (by funext a; fin_cases a <;> rfl)

variable [Finite α]

theorem supports_three : Supports α 3 3 := by
  intro R hr B hb X hx
  obtain ⟨a,b,c,x,y,z,u,v,w,h1,h2,h3,h4,h5,h6⟩ :=
    R.rank_three hr (hx 0) (hx 1) (hx 2)
  let p := ![a,b,c]
  let q := ![x,y,z]
  let r := ![u,v,w]
  apply CanFill.of_rows hb hr (t := 0) (by decide)
    (fun i => Fin.elim0 i) ![p,q,r]
  · intro i
    exact Fin.elim0 i
  · intro a
    fin_cases a
    · exact (range_three _ _ _).trans h1.symm
    · exact (range_three _ _ _).trans h2.symm
    exact (range_three _ _ _).trans h3.symm
  intro i
  rw [range_slot_three,range_eq_empty,empty_union]
  fin_cases i
  · exact h4
  · exact h5
  exact h6

theorem supports_four : Supports α 3 4 := by
  intro R hr B hb X hx
  obtain ⟨e,x,y,z,hb',hx',hy,hz,h⟩ := R.rank_four hr hb (hx 0) (hx 1) (hx 2)
  apply CanFill.of_rows hb hr (t := 1) (by decide) (fun _ => e) ![x,y,z]
  · exact fun _ => hb'
  · intro a
    fin_cases a
    · exact hx'
    · exact hy
    exact hz
  intro i
  rw [range_slot_three,range_const,singleton_union]
  exact h i

theorem supports_five : Supports α 3 5 := by
  intro R hr B hb X hx
  obtain ⟨a,b,x,y,z,ha,hb',_,hx',hy,hz,h⟩ := R.rank_five hr hb (hx 0) (hx 1) (hx 2)
  apply CanFill.of_rows hb hr (t := 2) (by decide) ![a,b] ![x,y,z]
  · intro j
    fin_cases j
    · exact ha
    exact hb'
  · intro j
    fin_cases j
    · exact hx'
    · exact hy
    exact hz
  intro i
  rw [range_slot_three,range_slot_two,insert_union,singleton_union]
  exact h i

theorem supports_all {n : ℕ} (hn : 3 ≤ n) : Supports α 3 n := by
  apply Supports.all (by decide) _ hn
  intro r hlo hhi
  obtain rfl|rfl|rfl : r = 3 ∨ r = 4 ∨ r = 5 := by omega
  · exact supports_three
  · exact supports_four
  exact supports_five

end Rota.Delta
