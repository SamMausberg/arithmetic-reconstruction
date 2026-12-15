import Arithmetic.Bases.FinalRow.RotaSixPacket0
import Arithmetic.Bases.FinalRow.RotaSixPacket1
import Arithmetic.Bases.FinalRow.RotaSixPacket2
import Arithmetic.Bases.FinalRow.RotaSixPacket3
import Arithmetic.Bases.FinalRow.RotaSixPacket4
import Arithmetic.Bases.FinalRow.RotaSixPacket5

/-! The complete verified equality between the 2,428 terms and
the difference of the two directed-edge expressions. -/
namespace Rota.Six.Bits

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def witnesses : List (Piece × List Word) :=
  [(part0,packet0), (part1,packet1), (part2,packet2), (part3,packet3),
   (part4,packet4), (part5,packet5), (part6,packet6), (part7,packet7),
   (part8,packet8), (part9,packet9), (part10,packet10), (part11,packet11),
   (part12,packet12), (part13,packet13), (part14,packet14), (part15,packet15),
   (part16,packet16), (part17,packet17), (part18,packet18), (part19,packet19),
   (part20,packet20)]

def Result (l : List (Piece × List Word)) (m : Option ℕ) : Prop :=
  legal l = true ∧ total l = m

theorem base : Result [] (some 0) := ⟨rfl,rfl⟩

theorem push {p : Piece} {r : List Word} {l : List (Piece × List Word)}
    {m n : Option ℕ} (hr : good r = true) (hm : batch p r = m) (hn : Result l n) :
    Result ((p,r) :: l) (mix m n) := by
  constructor
  · change (good r && legal l) = true
    rw [hr,hn.1]; rfl
  · change mix (batch p r) (total l) = _
    rw [hm,hn.2]

theorem retarget {l : List (Piece × List Word)} {m : Option ℕ}
    (h : Result l m) (he : m = target) : Result l target := he ▸ h

theorem accepted : Result witnesses target := by
  refine retarget (push packet0_legal packet0_pass (
    push packet1_legal packet1_pass (
    push packet2_legal packet2_pass (
    push packet3_legal packet3_pass (
    push packet4_legal packet4_pass (
    push packet5_legal packet5_pass (
    push packet6_legal packet6_pass (
    push packet7_legal packet7_pass (
    push packet8_legal packet8_pass (
    push packet9_legal packet9_pass (
    push packet10_legal packet10_pass (
    push packet11_legal packet11_pass (
    push packet12_legal packet12_pass (
    push packet13_legal packet13_pass (
    push packet14_legal packet14_pass (
    push packet15_legal packet15_pass (
    push packet16_legal packet16_pass (
    push packet17_legal packet17_pass (
    push packet18_legal packet18_pass (
    push packet19_legal packet19_pass (
    push packet20_legal packet20_pass (
    base)))))))))))))))))))))) ?_
  decide +kernel

theorem legal_witnesses : legal witnesses = true := accepted.1
theorem checked : total witnesses = target := accepted.2

theorem target_valid : target.isSome := by decide +kernel
end Rota.Six.Bits
