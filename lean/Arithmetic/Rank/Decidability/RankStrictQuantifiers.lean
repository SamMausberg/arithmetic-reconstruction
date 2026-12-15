import Arithmetic.Rank.Decidability.RankStrictEnumerable
import Arithmetic.Rank.Decidability.RankGraphUpper

/-!
Existential quantification of a difference of two recursively enumerable
predicates gives a second-level formula. We give the direct reduction
to bounded evaluations of codes.
-/
namespace RankUniversal
open Encodable Denumerable Primrec
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln)

def PiTwo (P : ℕ → Prop) := SigmaTwo (fun e => ¬P e)

theorem PiTwo.precompose {P : ℕ → Prop} (h : PiTwo P) {f : ℕ → ℕ} (hf : Computable f) :
    PiTwo (fun n => P (f n)) := SigmaTwo.precompose h hf

theorem observation {α : Type} [Denumerable α] {P : α → Prop} (h : REPred P) :
    ∃ g : α → ℕ → Option ℕ, Computable₂ g ∧ ∀ a, ¬P a ↔ ∀ t, g a t = none := by
  obtain ⟨f,hf,he⟩ := reduces_halt (re_precompose h (Computable.ofNat α))
  refine ⟨fun a t => evaln t (ofNat Code (f (Encodable.encode a))) 0,?_,?_⟩
  · exact (Code.primrec_evaln.to_comp.comp
      ((Computable.snd.pair ((Computable.ofNat Code).comp (hf.comp
        (Computable.encode.comp Computable.fst)))).pair (Computable.const 0))).to₂
  · intro a
    rw [←nonhalt_iff]
    have hr := he (Encodable.encode a)
    simpa only [ofNat_encode,Halt] using not_congr hr

theorem sigma_difference {α : Type} [Denumerable α] {P Q : ℕ × α → Prop}
    (hp : REPred P) (hq : REPred Q) :
    SigmaTwo (fun e => ∃ a, P (e,a) ∧ ¬Q (e,a)) := by
  obtain ⟨f,hf,hP⟩ := observation hp
  obtain ⟨g,hg,hQ⟩ := observation hq
  let v (a : ℕ) := ofNat (α × ℕ) a
  let p (z : (ℕ × ℕ) × ℕ) := (z.1.1,(v z.1.2).1)
  refine ⟨fun z => f (p z) (v z.1.2).2 ≠ none ∧ g (p z) z.2 = none,?_,?_⟩
  · have h : Computable (fun z : (ℕ × ℕ) × ℕ => v z.1.2) :=
      (Computable.ofNat (α × ℕ)).comp (Computable.snd.comp Computable.fst)
    have hr : Computable p :=
      (Computable.fst.comp Computable.fst).pair (Computable.fst.comp h)
    have hd : PrimrecPred (fun z : Option ℕ × Option ℕ => z.1 ≠ none ∧ z.2 = none) :=
      (Primrec.eq.comp fst (const none)).not.and (Primrec.eq.comp snd (const none))
    exact ComputablePred.computable_of_manyOneReducible
      ⟨_,(hf.comp hr (Computable.snd.comp h)).pair (hg.comp hr Computable.snd),
        fun _ => Iff.rfl⟩ hd.computablePred
  · intro e
    constructor
    · rintro ⟨a,h₁,h₂⟩
      have ht := mt (hP (e,a)).mpr (not_not.mpr h₁)
      push_neg at ht
      obtain ⟨u,hu⟩ := ht
      refine ⟨Encodable.encode (a,u),fun t => ?_⟩
      simpa only [p,v,ofNat_encode] using And.intro hu ((hQ _).mp h₂ t)
    · rintro ⟨c,h⟩
      refine ⟨(v c).1,?_,(hQ _).mpr (fun t => (h t).2)⟩
      by_contra hn
      exact (h 0).1 ((hP _).mp hn (v c).2)

end RankUniversal
