import Arithmetic.Arrangements.ExactSequences.VirtualWords
import Arithmetic.Rank.Fields.RankPrimeCheck
import Arithmetic.Rank.Fields.RankPrimeIndex
import Mathlib.Algebra.Field.ZMod

/-!
A single recursively enumerable test, independent of the ambient field.
A virtual exact sequence over any field passes. Passing implies Hom
order over the rationals or over a prime field.
-/
noncomputable section
namespace Virtual
open RankHom RankUniversal RankUniversal.Postfix Primrec
open Syntax

abbrev Candidate := Params × ℕ × ℕ × Witness

def valid (s : Code) (y : Candidate) : Prop :=
  0 < y.1.1 ∧ (y.2.2.1 = 0 ∨ Nat.Prime y.2.2.1) ∧
  Valid y.2.2.1 (request.system (s,y.1) y.2.1) y.2.2.2 ∧ y.2.2.2.2.1 = 0

def Seen (s : Code) := ∃ y, valid s y

theorem seen_re : REPred Seen := by
  have hp : Primrec fun z : Code × Candidate => z.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hw : Primrec fun z : Code × Candidate => z.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have hc : Primrec fun z : Code × Candidate => z.2.2.1 := fst.comp (snd.comp snd)
  have hi : Primrec fun z : Code × Candidate => (z.1,z.2.1) := fst.pair (fst.comp snd)
  have h : PrimrecPred (fun z : Code × Candidate => valid z.1 z.2) :=
    (nat_lt.comp (const 0) (fst.comp (fst.comp snd))).and
      (((Primrec.eq.comp hp (const 0)).or (Calendar.prime_test.comp hp)).and
        ((Calendar.Variable.vvalid hp (request.system_prim.comp hi hc) hw).and
          (Primrec.eq.comp (fst.comp (snd.comp hw)) (const 0))))
  exact re_exists h

theorem stable_seen {K : Type*} [Field K] {s : Code} (h : Stable K s) : Seen s := by
  obtain ⟨t,ht,V,hV⟩ := (stable_iff s).mp h
  obtain ⟨c,hc⟩ := Laws.solve hV
  obtain ⟨w,hw,hz⟩ := (zero_certificate K _).mp hc
  exact ⟨(t,c,ringChar K,w),ht,(CharP.char_is_prime_or_zero K (ringChar K)).symm,hw,hz⟩

theorem order_of_valid {s : Code} {y : Candidate} (h : valid s y)
    (K : Type*) [Field K] (he : ringChar K = y.2.2.1) : Dominates K s := by
  have hp : Solvable K (request.system (s,y.1) y.2.1) := by
    rw [zero_certificate,he]
    exact ⟨_,h.2.2⟩
  obtain ⟨d,hd,hx⟩ := hp
  obtain ⟨V,hV⟩ := (Laws.system_iff _ _ _ _ _).mp hx
  exact block_order hd ((stable_iff s).mpr ⟨y.1,h.1,_,hV⟩)

theorem seen_sound {s : Code} (h : Seen s) : ∃ (K : Type) (_ : Field K), Dominates K s := by
  obtain ⟨y,hy⟩ := h
  rcases hy.2.1 with h0|hp
  · exact ⟨ℚ,inferInstance,order_of_valid hy ℚ ((ringChar.eq ℚ 0).trans h0.symm)⟩
  · haveI : Fact (Nat.Prime y.2.2.1) := ⟨hp⟩
    exact ⟨ZMod y.2.2.1,inferInstance,
      order_of_valid hy (ZMod y.2.2.1) (ringChar.eq (ZMod y.2.2.1) y.2.2.1)⟩

end Virtual
