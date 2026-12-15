import Arithmetic.Bases.Packing.RotaCore
import Arithmetic.Bases.RepeatedPoints.RotaFullAssembleBlocks
import Arithmetic.Bases.Exchanges.RotaRouted
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Conditional assembly of the unrestricted-multiplicity high-girth theorem

The five inputs are separated explicitly. The finite concentration branch,
finite-support reduction and the d=0 case are unconditional.
-/
noncomputable section
open scoped Classical
universe u v
namespace Rota.Full.Assembly
open Set Matroid Girth

variable {β : Type u} {ι : Type v} [Fintype β] [Fintype ι]
    {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

lemma input_size (hr : M.eRank = n) (hb : ∀ i, M.IsBase (B i))
    (hι : Fintype.card ι = n) (hcov : ∀ p, ∃ i, p ∈ B i) :
    Fintype.card β ≤ n^2 := by
  have he : ⋃ i, B i = Set.univ := eq_univ_of_forall fun p ↦ mem_iUnion.mpr (hcov p)
  have hh := Set.ncard_iUnion_le_of_fintype B
  have hm (i : ι) : (B i).ncard = n := Concentrated.base_size hr (hb i)
  rw [he,Set.ncard_univ,Nat.card_eq_fintype_card] at hh
  simpa [hm,hι,sq] using hh

lemma divide (groups : GroupsAssertion β ι) (flats : FlatsAssertion β ι)
    (blocks : BlocksAssertion β ι) (frame : FrameAssertion β ι)
    (mobile : MoveAssertion β ι) (P : Params n d L h k m)
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : M.eRank = n)
    (hb : ∀ i, M.IsBase (B i)) (hcov : ∀ p, ∃ i, p ∈ B i)
    (hg : HighGirth M n d) : Rearrangement M B := by
  by_cases near : ∃ S : Set β, S.ncard ≤ n ∧ 10^120 * loss B S ≤ n^2
  · obtain ⟨S,hs,hl⟩ := near
    have hlarge : 10^150 * d ≤ n := by
      refine le_trans (Nat.mul_le_mul_right _ ?_) P.large
      exact P.lo.trans (P.Lk.trans (Nat.le_self_pow (by decide : 100 ≠ 0) _))
    exact core M B n d P.pos hlarge hι hM hr hb hcov hg S hs hl
  have hi : Inputs B n := by
    refine ⟨hι,input_size hr hb hι hcov,fun i ↦ Concentrated.base_size hr (hb i),?_,?_⟩
    · intro p
      obtain ⟨i,hi⟩ := hcov p
      exact Set.ncard_pos (toFinite _) |>.mpr ⟨i,hi⟩
    · intro S hs
      exact (lt_of_not_ge (fun hl ↦ near ⟨S,hs,hl⟩)).le
  exact far groups flats blocks frame mobile P hi hM hr hb hg

end Rota.Full.Assembly

namespace Rota.Girth
open Full Full.Assembly

/-- All cardinal scales are explicit. Universes of the point and row
types are independent. The ambient ground set can be infinite. -/
theorem unrestricted_girth_of
    (groups : ∀ (β : Type u) (ι : Type v) [Fintype β] [Fintype ι], GroupsAssertion β ι)
    (flats : ∀ (β : Type u) (ι : Type v) [Fintype β] [Fintype ι], FlatsAssertion β ι)
    (blocks : ∀ (β : Type u) (ι : Type v) [Fintype β] [Fintype ι], BlocksAssertion β ι)
    (frame : ∀ (β : Type u) (ι : Type v) [Fintype β] [Fintype ι], FrameAssertion β ι)
    (mobile : ∀ (β : Type u) (ι : Type v) [Fintype β] [Fintype ι], MoveAssertion β ι)
    {β : Type u} {ι : Type v} [Fintype ι]
    (M : Matroid β) (B : ι → Set β) (d : ℕ)
    (hbig : (2*10^150*(10^150)^300)^100 * d ≤ Fintype.card ι)
    (hr : M.eRank = Fintype.card ι) (hb : ∀ i, M.IsBase (B i))
    (hg : ∀ X ⊆ ⋃ i, B i, X.ncard ≤ Fintype.card ι - d → M.Indep X) :
    Rearrangement M B := by
  by_cases hd : d = 0
  · exact bounded_repetition M B (by rw [hd,mul_zero]; exact Nat.zero_le _)
      rfl hr hb (fun _ ↦ Or.inr hd) hg
  have P : Full.Params (Fintype.card ι) d (10^150) ((10^150)^300)
      (2*10^150*(10^150)^300) (Fintype.card ι / (2*10^150*(10^150)^300)^5) :=
    ⟨le_rfl,le_rfl,rfl,rfl,Nat.one_le_iff_ne_zero.mpr hd,hbig⟩
  letI : Nonempty ι := Fintype.card_pos_iff.mp P.npos
  apply on_support M B (Fintype.card ι) d hr hb hg
  intro γ _ N T hN hn hT hcov hhigh
  exact divide (groups γ ι) (flats γ ι) (blocks γ ι) (frame γ ι) (mobile γ ι)
    P rfl hN hn hT hcov hhigh

end Rota.Girth
