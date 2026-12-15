import Arithmetic.Rank.Decidability.RankSigmaAbstract

/-!
The second level of the arithmetical hierarchy, under computable
many-one reductions. Non-totality is complete by parameterization of
a partial search through the counterexamples to a candidate.
-/
namespace RankUniversal
open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln)

def SigmaTwo (P : ℕ → Prop) :=
  ∃ R : (ℕ × ℕ) × ℕ → Prop, ComputablePred R ∧
    ∀ e, P e ↔ ∃ a, ∀ t, R ((e,a),t)

def CompleteTwo (P : ℕ → Prop) := SigmaTwo P ∧ ∀ Q, SigmaTwo Q → Q ≤₀ P

def NonTotal (e : ℕ) := ∃ a, ¬((ofNat Code e).eval a).Dom

theorem nonhalt_iff (e a : ℕ) :
    ¬((ofNat Code e).eval a).Dom ↔ ∀ t, evaln t (ofNat Code e) a = none := by
  rw [Part.dom_iff_mem]
  simp only [Code.evaln_complete]
  constructor
  · intro h t
    cases ht : evaln t (ofNat Code e) a with
    | none => rfl
    | some v => exact False.elim (h ⟨v,t,ht⟩)
  · rintro h ⟨v,t,hv⟩
    rw [h] at hv
    contradiction

theorem nonTotal_sigma : SigmaTwo NonTotal := by
  refine ⟨fun z => evaln z.2 (ofNat Code z.1.1) z.1.2 = none,?_,?_⟩
  · have h : Primrec (fun z : (ℕ × ℕ) × ℕ => evaln z.2 (ofNat Code z.1.1) z.1.2) :=
      Code.primrec_evaln.comp ((Primrec.snd.pair
        ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp Primrec.fst))
    exact (Primrec.eq.comp h (Primrec.const none)).computablePred
  · intro e
    exact exists_congr (fun a => nonhalt_iff e a)

theorem reduces_nonTotal {P : ℕ → Prop} (hp : SigmaTwo P) : P ≤₀ NonTotal := by
  obtain ⟨R,hR,hp⟩ := hp
  obtain ⟨f,hf,rfl⟩ := ComputablePred.computable_iff.mp hR
  let g : ℕ → ℕ → Option ℕ := fun m t => cond (f (Nat.unpair m,t)) none (some 0)
  have hg : Computable₂ g :=
    ((hf.comp ((Computable.unpair.comp Computable.fst).pair Computable.snd)).cond
      (Computable.const none) (Computable.const (some 0))).to₂
  have hd (e a : ℕ) :
      ¬(Nat.rfindOpt (g (Nat.pair e a))).Dom ↔ ∀ t, f ((e,a),t) = true := by
    rw [Nat.rfindOpt_dom]
    constructor
    · intro h t
      cases ht : f ((e,a),t) with
      | true => rfl
      | false => exact False.elim (h ⟨t,0,by simp [g,ht]⟩)
    · rintro h ⟨t,n,hn⟩
      simp [g,h] at hn
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (Partrec.rfindOpt hg))
  refine ⟨fun e => encode (c.curry e),?_,?_⟩
  · exact (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)).to_comp
  · intro e
    rw [hp e,NonTotal,ofNat_encode]
    apply exists_congr
    intro a
    rw [Code.eval_curry,hc]
    exact (hd e a).symm

theorem nonTotal_complete : CompleteTwo NonTotal :=
  ⟨nonTotal_sigma,fun _ h => reduces_nonTotal h⟩

theorem CompleteTwo.undecidable {P : ℕ → Prop} (hp : CompleteTwo P) :
    ¬ComputablePred P := by
  let halt (e : ℕ) := ((ofNat Code e).eval 0).Dom
  have hs : SigmaTwo halt := by
    refine ⟨fun z => evaln z.1.2 (ofNat Code z.1.1) 0 ≠ none,?_,?_⟩
    · have h : Primrec (fun z : (ℕ × ℕ) × ℕ => evaln z.1.2 (ofNat Code z.1.1) 0) :=
        Code.primrec_evaln.comp (((Primrec.snd.comp Primrec.fst).pair
          ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.fst))).pair (Primrec.const 0))
      exact (Primrec.eq.comp h (Primrec.const none)).not.computablePred
    · intro e
      unfold halt
      have he := not_congr (nonhalt_iff e 0)
      simpa [not_forall] using he
  intro h
  have h' := ComputablePred.computable_of_manyOneReducible (hp.2 halt hs) h
  have hr : (fun c : Code => (c.eval 0).Dom) ≤₀ halt :=
    ⟨encode,Computable.encode,fun c => by simp [halt]⟩
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hr h')

namespace Search

def universal (x : Fin 3 → ℕ) : ℕ :=
  cond (evaln (x 2) (ofNat Code (x 0)) (x 1)).isSome 1 0

theorem universal_prim : Primrec universal := by
  have h (i : Fin 3) : Primrec (fun x : Fin 3 → ℕ => x i) :=
    Primrec.fin_app.comp Primrec.id (Primrec.const i)
  exact (Primrec.option_isSome.comp (Code.primrec_evaln.comp
    (((h 2).pair ((Primrec.ofNat Code).comp (h 0))).pair (h 1)))).cond
      (Primrec.const 1) (Primrec.const 0)

theorem universal_iff (e : ℕ) : Hole universal e ↔ NonTotal e := by
  apply exists_congr
  intro a
  rw [nonhalt_iff]
  apply forall_congr'
  intro t
  change (cond (evaln t (ofNat Code e) a).isSome 1 0 : ℕ) = 0 ↔ _
  cases evaln t (ofNat Code e) a <;> simp

end Search
end RankUniversal
