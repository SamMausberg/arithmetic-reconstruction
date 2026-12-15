import Arithmetic.Rank.Fields.RankIneqPrimitive
import Arithmetic.Rank.Fields.RankPrimeCheck
import Arithmetic.Rank.Fields.RankPrimeCofinite
import Arithmetic.Rank.Decidability.RankSigmaThree

/-!
Failure admits finite certificates uniformly in the characteristic.
Failure over characteristic zero spreads to all sufficiently large primes.
-/
namespace RankIneq
open RankUniversal RankUniversal.Postfix Primrec Filter
open RankUniversal.Calendar (FieldAt prime prime_prim)
noncomputable section

def Refuted (p : ℕ) (s : Input) :=
  ∃ w : Witness, Valid p (system s) w ∧ w.2.1 < s.2.2.1 * w.1

theorem field_test (K : Type*) [Field K] (p : ℕ) [CharP K p] (s : Input) :
    ¬Holds K s ↔ Refuted p s := by
  rw [holds_iff,certificate_lower,ringChar.eq K p]
  constructor
  · intro h
    by_contra hc
    apply h
    rintro _ ⟨w,hw,rfl⟩
    rw [ratio,le_div_iff₀ (Nat.cast_pos.mpr hw.1)]
    have hh : s.2.2.1 * w.1 ≤ w.2.1 := le_of_not_gt fun h => hc ⟨w,hw,h⟩
    exact_mod_cast hh
  · rintro ⟨w,hw,hh⟩ h
    have hi := h (show ratio w ∈ certificates p (system s) from ⟨w,hw,rfl⟩)
    rw [ratio,le_div_iff₀ (Nat.cast_pos.mpr hw.1)] at hi
    exact hh.not_ge (by exact_mod_cast hi)

theorem char_only {K L : Type*} [Field K] [Field L] {p : ℕ}
    [CharP K p] [CharP L p] (s : Input) :
    Holds K s ↔ Holds L s :=
  not_iff_not.mp ((field_test K p s).trans (field_test L p s).symm)

theorem refuted_re {α : Type} [Primcodable α] {p : α → ℕ} {s : α → Input}
    (hp : Primrec p) (hs : Primrec s) :
    REPred fun a => Refuted (p a) (s a) := by
  have h : PrimrecPred (fun z : α × Witness =>
      Valid (p z.1) (system (s z.1)) z.2 ∧ z.2.2.1 < (s z.1).2.2.1 * z.2.1) :=
    (Calendar.Variable.vvalid (hp.comp fst) (primitive.comp (hs.comp fst)) snd).and
      (nat_lt.comp (fst.comp (snd.comp snd)) (nat_mul.comp
        (fst.comp (snd.comp (snd.comp (hs.comp fst)))) (fst.comp snd)))
  exact re_exists h

theorem upper (K : Type*) [Field K] :
    REPred fun s => ¬Holds K s :=
  (refuted_re (const (ringChar K)) Primrec.id).of_eq fun s => (field_test K (ringChar K) s).symm

theorem prime_upper (s : Input) : REPred fun n => ¬Holds (FieldAt n) s :=
  (refuted_re prime_prim (const s)).of_eq fun n => (field_test _ (prime n) _).symm

theorem spreads {s : Input} (h : ¬Holds ℚ s) :
    ∀ᶠ n in atTop, ¬Holds (FieldAt n) s := by
  obtain ⟨w,hw,hlt⟩ := (field_test ℚ 0 s).mp h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Calendar.Specialize.valid hw)
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn => (field_test _ (prime n) s).mpr ⟨w,?_,hlt⟩⟩
  exact hN _ (hn.trans ((Nat.nth_strictMono Nat.infinite_setOf_prime).id_le n))

end
end RankIneq
