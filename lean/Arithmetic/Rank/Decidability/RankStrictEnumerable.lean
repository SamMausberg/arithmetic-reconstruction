import Arithmetic.Rank.Decidability.RankSigmaHierarchy

/-!
Recursively enumerable predicates and completeness under computable
many-one reductions. We use the domain of the partial evaluator at
input zero as the complete predicate.
-/
namespace RankUniversal
open Encodable Denumerable
open Nat.Partrec (Code)

variable {α β : Type} [Primcodable α] [Primcodable β]

def CompleteRE (P : α → Prop) :=
  REPred P ∧ ∀ Q : ℕ → Prop, REPred Q → Q ≤₀ P

theorem re_precompose {P : β → Prop} {f : α → β} (h : REPred P) (hf : Computable f) :
    REPred (fun a => P (f a)) := by
  unfold REPred at h ⊢
  exact h.comp hf

theorem re_reduces {P : α → Prop} {Q : β → Prop} (hr : P ≤₀ Q) (hq : REPred Q) :
    REPred P := by
  obtain ⟨f,hf,he⟩ := hr
  exact (re_precompose hq hf).of_eq (fun x => (he x).symm)

theorem re_exists {γ : Type} [Denumerable γ] {P : α × γ → Prop} (h : PrimrecPred P) :
    REPred (fun a => ∃ w, P (a,w)) := by
  obtain ⟨f,hf,rfl⟩ := ComputablePred.computable_iff.mp h.computablePred
  let g : α → ℕ → Option ℕ := fun a n => cond (f (a,ofNat γ n)) (some 0) none
  have hg : Computable₂ g :=
    ((hf.comp (Computable.fst.pair ((Computable.ofNat γ).comp Computable.snd))).cond
      (Computable.const (some 0)) (Computable.const none)).to₂
  apply (Partrec.rfindOpt hg).dom_re.of_eq
  intro a
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n,m,hm⟩
    refine ⟨ofNat γ n,?_⟩
    cases he : f (a,ofNat γ n) with
    | true => exact he
    | false => simp [g,he] at hm
  · rintro ⟨w,hw⟩
    exact ⟨Encodable.encode w,0,by simp [g,hw]⟩

def Halt (e : ℕ) := ((ofNat Code e).eval 0).Dom

theorem halt_re : REPred Halt :=
  (Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0)).dom_re

theorem halt_not_co_re : ¬REPred (fun e => ¬Halt e) := by
  intro h
  apply ComputablePred.halting_problem_not_re 0
  apply (re_precompose h (Computable.encode (α := Code))).of_eq
  intro c
  simp [Halt]

theorem reduces_halt {P : ℕ → Prop} (hp : REPred P) : P ≤₀ Halt := by
  unfold REPred at hp
  have h := (hp.comp (Computable.fst.comp Computable.unpair)).map
    (Computable.const (0:ℕ)).to₂
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  refine ⟨fun e => Encodable.encode (c.curry e),?_,?_⟩
  · exact (Primrec.encode.comp
      (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)).to_comp
  · intro e
    rw [Halt,ofNat_encode,Code.eval_curry,hc]
    simp [Nat.unpair_pair,Part.dom_iff_mem,Part.mem_assert_iff]

theorem halt_complete : CompleteRE Halt := ⟨halt_re,fun _ h => reduces_halt h⟩

theorem CompleteRE.of_halt {P : α → Prop} (hp : REPred P) (h : Halt ≤₀ P) :
    CompleteRE P :=
  ⟨hp,fun _ hq => (reduces_halt hq).trans h⟩

theorem CompleteRE.undecidable {P : α → Prop} (h : CompleteRE P) : ¬ComputablePred P := by
  intro hp
  apply halt_not_co_re
  exact (ComputablePred.computable_of_manyOneReducible (h.2 Halt halt_re) hp).not.to_re

end RankUniversal
