import Arithmetic.Rank.Decidability.RankSigmaThree
import Arithmetic.Rank.Machines.RankTapeReal

/-!
The existence of a total row in a universal partial function is complete
at the third level. A bounded oracle gives a primitive-recursive sequence
of approximations to its search predicate.
-/
namespace RankUniversal.Cells
open Primrec Encodable Denumerable Filter
open scoped Classical
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln)
noncomputable section

def CompleteThree (P : ℕ → Prop) := SigmaThree P ∧ ∀ Q, SigmaThree Q → Q ≤₀ P

def totalRow (e : ℕ) := ∃ a, ∀ b, ((ofNat Code e).eval (Nat.pair a b)).Dom

theorem row_sigma : SigmaThree totalRow := by
  refine ⟨fun z => evaln z.2 (ofNat Code z.1.1.1) (Nat.pair z.1.1.2 z.1.2) ≠ none,?_,?_⟩
  · have h : Primrec (fun z : ((ℕ × ℕ) × ℕ) × ℕ =>
        evaln z.2 (ofNat Code z.1.1.1) (Nat.pair z.1.1.2 z.1.2)) :=
      Code.primrec_evaln.comp ((snd.pair ((Primrec.ofNat Code).comp
        (fst.comp (fst.comp fst)))).pair
        (Tape.pair_prim.comp (snd.comp (fst.comp fst)) (snd.comp fst)))
    exact (Primrec.eq.comp h (const none)).not.computablePred
  · intro e
    apply exists_congr
    intro a
    apply forall_congr'
    intro b
    simpa only [not_not,not_forall] using not_congr (nonhalt_iff e (Nat.pair a b))

theorem row_reduction {Q : ℕ → Prop} (hp : SigmaThree Q) :
    ∃ f, Primrec f ∧ ∀ e, Q e ↔ totalRow (f e) := by
  obtain ⟨R,hR,hQ⟩ := hp
  obtain ⟨f,hf,rfl⟩ := ComputablePred.computable_iff.mp hR
  let arg (m : ℕ) := ((m.unpair.1,m.unpair.2.unpair.1),m.unpair.2.unpair.2)
  let g (m t : ℕ) := cond (f (arg m,t)) (some 0) (none : Option ℕ)
  have ha : Computable arg := by
    have h := Computable.unpair.comp (Computable.snd.comp Computable.unpair)
    exact ((Computable.fst.comp Computable.unpair).pair
      (Computable.fst.comp h)).pair (Computable.snd.comp h)
  have hg : Computable₂ g :=
    ((hf.comp ((ha.comp Computable.fst).pair Computable.snd)).cond
      (Computable.const (some 0)) (Computable.const none)).to₂
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (Partrec.rfindOpt hg))
  refine ⟨fun e => Encodable.encode (c.curry e),?_,?_⟩
  · exact (Primrec.encode.comp (Code.primrec₂_curry.comp (const c) Primrec.id))
  · intro e
    rw [hQ,totalRow,ofNat_encode]
    apply exists_congr
    intro a
    apply forall_congr'
    intro b
    rw [Code.eval_curry,hc,Nat.rfindOpt_dom]
    simp only [g,arg,Nat.unpair_pair]
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨v,0,by simp [hv]⟩
    · rintro ⟨v,r,hv⟩
      refine ⟨v,?_⟩
      cases hu : f (((e,a),b),v) with
      | true => rfl
      | false => simp [hu] at hv

theorem row_complete : CompleteThree totalRow := by
  refine ⟨row_sigma,?_⟩
  intro Q hQ
  obtain ⟨f,hf,he⟩ := row_reduction hQ
  exact ⟨f,hf.to_comp,he⟩

def oracle (x : Fin 3 → ℕ) : ℕ :=
  if ((ofNat Code (x 0)).eval (Nat.pair (x 1) (x 2))).Dom then 0 else 1

def trial (t : ℕ) (x : Fin 3 → ℕ) : ℕ :=
  if evaln t (ofNat Code (x 0)) (Nat.pair (x 1) (x 2)) = none then 1 else 0

theorem trial_prim : Primrec₂ trial := by
  have h (i : Fin 3) : Primrec (fun z : ℕ × (Fin 3 → ℕ) => z.2 i) :=
    fin_app.comp snd (const i)
  exact Primrec₂.mk <| Primrec.ite (Primrec.eq.comp (Code.primrec_evaln.comp
    ((fst.pair ((Primrec.ofNat Code).comp (h 0))).pair (Tape.pair_prim.comp (h 1) (h 2))))
    (const none)) (const 1) (const 0)

theorem trial_mono (t : ℕ) (x : Fin 3 → ℕ) :
    trial t x = 0 → trial (t+1) x = 0 := by
  unfold trial
  cases h : evaln t (ofNat Code (x 0)) (Nat.pair (x 1) (x 2)) with
  | none => simp
  | some a =>
    have h' : evaln (t+1) (ofNat Code (x 0)) (Nat.pair (x 1) (x 2)) = some a :=
      Code.evaln_mono (Nat.le_succ _) h
    simp [h']

theorem trial_limit (x : Fin 3 → ℕ) : ∀ᶠ t in atTop, trial t x = oracle x := by
  by_cases h : ((ofNat Code (x 0)).eval (Nat.pair (x 1) (x 2))).Dom
  · obtain ⟨a,ha⟩ := Part.dom_iff_mem.mp h
    obtain ⟨t,ht⟩ := Code.evaln_complete.mp ha
    filter_upwards [eventually_ge_atTop t] with n hn
    have he : evaln n (ofNat Code (x 0)) (Nat.pair (x 1) (x 2)) = some a :=
      Code.evaln_mono hn ht
    simp [trial,oracle,h,he]
  · have he := (nonhalt_iff _ _).mp h
    exact Eventually.of_forall (fun n => by simp [trial,oracle,h,he n])

theorem oracle_row (e : ℕ) : Search.Hole oracle e ↔ totalRow e := by
  apply exists_congr
  intro a
  apply forall_congr'
  intro b
  change (if ((ofNat Code e).eval (Nat.pair a b)).Dom then (0:ℕ) else 1) = 0 ↔ _
  split <;> simp_all

end
end RankUniversal.Cells
