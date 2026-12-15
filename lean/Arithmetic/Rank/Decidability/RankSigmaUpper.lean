import Arithmetic.Rank.Decidability.RankSigmaCheck
import Arithmetic.Rank.Decidability.RankSigmaFamily

/-!
The upper bound in the arithmetical hierarchy for arbitrary polynomial
matrices in postfix notation. The characteristic is a single fixed
parameter. No operations in the given field appear in the algorithm.
-/
namespace RankUniversal.Postfix
open Primrec Denumerable Encodable

def Better (u v : Witness) := u.2.1 * v.1 ≤ v.2.1 * u.1

theorem better_iff {u v : Witness} (hu : 0 < u.1) (hv : 0 < v.1) :
    Better u v ↔ ratio u ≤ ratio v := by
  rw [ratio,ratio,div_le_div_iff₀ (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hv)]
  unfold Better
  exact_mod_cast Iff.rfl

def test (p : ℕ) (s : Instance) (u v : Witness) :=
  Valid p s u ∧ (¬ Valid p s v ∨ Better u v)

theorem test_prim {α : Type*} [Primcodable α] (p : ℕ)
    {s : α → Instance} {u v : α → Witness} (hs : Primrec s) (hu : Primrec u) (hv : Primrec v) :
    PrimrecPred (fun a => test p (s a) (u a) (v a)) :=
  (valid_prim p hs hu).and ((valid_prim p hs hv).not.or
    (nat_le.comp (nat_mul.comp (fst.comp (snd.comp hu)) (fst.comp hv))
      (nat_mul.comp (fst.comp (snd.comp hv)) (fst.comp hu))))

theorem selection (p : ℕ) (s : Instance) :
    (∃ x, IsLeast (certificates p s) x) ↔ ∃ u, ∀ v, test p s u v := by
  constructor
  · rintro ⟨x,⟨u,hu,rfl⟩,h⟩
    refine ⟨u,fun v => ⟨hu,?_⟩⟩
    by_cases hv : Valid p s v
    · exact Or.inr ((better_iff hu.1 hv.1).mpr (h ⟨v,hv,rfl⟩))
    · exact Or.inl hv
  · rintro ⟨u,h⟩
    have hu := (h u).1
    refine ⟨_,⟨u,hu,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (better_iff hu.1 hv.1).mp ((h v).2.resolve_left (not_not.mpr hv))

def Problem (K : Type*) [Field K] (e : ℕ) :=
  Attains (K := K) (matrix (ofNat Instance e))

theorem encoded_iff (K : Type*) [Field K] (s : Instance) :
    Problem K (encode s) ↔ Attains (K := K) (matrix s) := by
  rw [Problem,ofNat_encode]

theorem upper (K : Type*) [Field K] : SigmaTwo (Problem K) := by
  refine ⟨fun z => test (ringChar K) (ofNat Instance z.1.1) (ofNat Witness z.1.2)
    (ofNat Witness z.2),?_,?_⟩
  · exact (test_prim _ ((Primrec.ofNat Instance).comp (fst.comp fst))
      ((Primrec.ofNat Witness).comp (snd.comp fst))
      ((Primrec.ofNat Witness).comp snd)).computablePred
  · intro e
    let s := ofNat Instance e
    have he : Problem K e ↔ ∃ u, ∀ v, test (ringChar K) s u v := by
      rw [←selection]
      exact exists_congr (least_iff K s)
    rw [he]
    constructor
    · rintro ⟨u,h⟩
      exact ⟨encode u,fun v => by simpa only [ofNat_encode] using h (ofNat Witness v)⟩
    · rintro ⟨u,h⟩
      exact ⟨ofNat Witness u,fun v => by simpa only [ofNat_encode] using h (encode v)⟩

end RankUniversal.Postfix
