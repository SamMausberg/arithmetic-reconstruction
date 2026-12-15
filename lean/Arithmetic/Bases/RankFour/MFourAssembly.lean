import Arithmetic.Bases.RankFour.MFourVerifySO
import Arithmetic.Bases.RankFour.MFourVerifySS
import Arithmetic.Bases.RankFour.MFourVerifySC
import Arithmetic.Bases.RankFour.MFourVerifyCC
import Arithmetic.Bases.RankFour.MFourSplit

/-! Symmetry reduction and the four-slot completion theorem. -/
noncomputable section
open Set
namespace Rota.FourSlots
open Delta
variable {α : Type*} {X Y : Set α} {R : Rank α} {Q : Fin 4 → Rank α}
    {x y : Fin 4 → α}

lemma Solves.flip (h : Solves Q Y X) : Solves Q X Y := by
  obtain ⟨g,f,hg,hf,h⟩ := h
  exact ⟨f,g,hf,hg,fun j ↦ by rw [pair_comm]; exact h j⟩

def turn : Equiv.Perm (Fin 4) := Equiv.swap 2 3

lemma Compatible.turn (h : Compatible R Q) : Compatible R (Q ∘ FourSlots.turn) :=
  ⟨fun j ↦ h.small _, h.first, fun S ↦ by
    change R S ≤ Q 3 S + Q 2 S
    rw [Nat.add_comm]
    exact h.second S, fun j ↦ h.inc _⟩

lemma Solves.turn (h : Solves (Q ∘ FourSlots.turn) X Y) : Solves Q X Y := by
  obtain ⟨f,g,hf,hg,h⟩ := h
  let σ := FourSlots.turn.symm
  refine ⟨f ∘ σ,g ∘ σ,(σ.surjective.range_comp f).trans hf,
    (σ.surjective.range_comp g).trans hg,fun j ↦ ?_⟩
  simpa [σ] using h (σ j)

variable [Finite α]

lemma same_case (hq : Compatible R Q) (hn : R univ = 4)
    (hx : R.Base (range x)) (hy : R.Base Y) (mx : Mark Q x .same) :
    Solves Q (range x) Y := by
  obtain ⟨y,rfl,s,my⟩ := mark_row hq hy hn
  let T : Table α := ⟨R,Q,hq,x,y,hx,hy,
    inj_of_card x ((R.base_ncard hx).trans hn),inj_of_card y ((R.base_ncard hy).trans hn)⟩
  cases s with
  | same => exact T.sameSame mx my
  | opposite => exact T.sameOpposite mx my
  | crossed => exact T.sameCrossed mx my

lemma opposite_case (hq : Compatible R Q) (hn : R univ = 4)
    (hx : R.Base (range x)) (hy : R.Base Y) (mx : Mark Q x .opposite) :
    Solves Q (range x) Y := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := mx
  exact (same_case hq.turn hn hx hy ⟨h₀,h₁,h₃,h₂⟩).turn

/-- Four rank-two quotients in complementary pairs have a completion by
    any two rank-four bases. Individual slots may have loops. -/
theorem complete (hq : Compatible R Q) (hn : R univ = 4)
    (hx : R.Base X) (hy : R.Base Y) : Solves Q X Y := by
  obtain ⟨x,rfl,s,mx⟩ := mark_row hq hx hn
  cases s with
  | same => exact same_case hq hn hx hy mx
  | opposite => exact opposite_case hq hn hx hy mx
  | crossed =>
    obtain ⟨y,rfl,t,my⟩ := mark_row hq hy hn
    cases t with
    | same => exact (same_case hq hn hy hx my).flip
    | opposite => exact (opposite_case hq hn hy hx my).flip
    | crossed =>
      let T : Table α := ⟨R,Q,hq,x,y,hx,hy,
        inj_of_card x ((R.base_ncard hx).trans hn),inj_of_card y ((R.base_ncard hy).trans hn)⟩
      exact T.crossedCrossed mx my

end Rota.FourSlots
