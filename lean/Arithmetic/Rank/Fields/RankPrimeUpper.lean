import Arithmetic.Rank.Fields.RankPrimeCheck
import Arithmetic.Rank.Fields.RankPrimeRealize
import Mathlib.Algebra.Field.ZMod

/-!
The converse for an arbitrary fixed finite graph. Its prime-indexed
finite-attainment locus is Σ²₀. The graph code may itself vary by a
primitive recursive function of the index.
-/
namespace RankUniversal.Calendar
open Primrec Postfix RankGap.Graph922
noncomputable section

instance primeFact (n : ℕ) : Fact (Nat.Prime (prime n)) := ⟨prime_prime n⟩

abbrev FieldAt (n : ℕ) := ZMod (prime n)

def Attained {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :=
  fractionalHaemers (FieldAt n) G ∈ ratios (FieldAt n) G

theorem attainment_test (K : Type*) [Field K] {m : ℕ} [CharP K m] (s : Graphs.GraphInput) :
    fractionalHaemers K (Graphs.graph s) ∈ ratios K (Graphs.graph s) ↔
      ∃ u, ∀ v, test m (Graphs.instanceCode s) u v := by
  have he := (Graphs.attainment K (Encodable.encode s)).symm.trans
    (Graphs.encoded_iff K s)
  rw [Graphs.decoded,Denumerable.ofNat_encode] at he
  rw [he,←selection,←Graphs.instance_costs,←ringChar.eq K m]
  exact exists_congr (Postfix.least_iff K _)

theorem uniform_upper {s : ℕ → Graphs.GraphInput} (hs : Primrec s) :
    SigmaTwo (fun n => Attained (Graphs.graph (s n)) n) := by
  refine ⟨fun z => test (prime z.1.1) (Graphs.instanceCode (s z.1.1))
    (Denumerable.ofNat Witness z.1.2) (Denumerable.ofNat Witness z.2),?_,?_⟩
  · exact (Variable.vtest (prime_prim.comp (fst.comp fst))
      (Graphs.instance_prim.comp (hs.comp (fst.comp fst)))
      ((Primrec.ofNat Witness).comp (snd.comp fst))
      ((Primrec.ofNat Witness).comp snd)).computablePred
  · intro n
    change Attained (Graphs.graph (s n)) n ↔ _
    rw [Attained,attainment_test (FieldAt n) (m := prime n)]
    constructor
    · rintro ⟨u,h⟩
      exact ⟨Encodable.encode u,fun v => by simpa only [Denumerable.ofNat_encode] using h (Denumerable.ofNat Witness v)⟩
    · rintro ⟨u,h⟩
      exact ⟨Denumerable.ofNat Witness u,fun v => by simpa only [Denumerable.ofNat_encode] using h (Encodable.encode v)⟩

theorem upper {V : Type} [Fintype V] (G : SimpleGraph V) : SigmaTwo (Attained G) := by
  obtain ⟨s,hs⟩ := Graphs.represents.{0} G
  have he : Attained G = Attained (Graphs.graph s) := by
    funext n
    have hr : ratios (FieldAt n) G = ratios (FieldAt n) (Graphs.graph s) := by
      ext y
      simp only [ratios,Set.mem_setOf_eq,hs (FieldAt n)]
    rw [Attained,Attained,fractionalHaemers,fractionalHaemers,hr]
  rw [he]
  exact uniform_upper (Primrec.const s)

theorem Spectrum.attained {s : Graphs.GraphInput} {P : ℕ → Prop} {x y}
    (h : Spectrum.{0} s P x y) : Attained (Graphs.graph s) = P := by
  funext n
  apply propext
  have hp := h.at_prime n (FieldAt n)
  rw [Attained,hp.value]
  exact hp.attained

theorem classification (P : ℕ → Prop) :
    SigmaTwo P ↔ ∃ k : ℕ, ∃ G : SimpleGraph (Fin k), Attained G = P := by
  constructor
  · intro h
    obtain ⟨s,x,y,hs⟩ := realize.{0} h
    exact ⟨s.1,Graphs.graph s,hs.attained⟩
  · rintro ⟨k,G,rfl⟩
    exact upper G

end
end RankUniversal.Calendar
