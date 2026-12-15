import Arithmetic.Rank.Fields.RankPrimeIndex
import Arithmetic.Rank.Fields.RankPrimeProgram

/-!
Every second-level set may be hardwired into the same kind of schedule.
The characteristic selects its prime index. The graph will be independent
of both the index and the field.
-/
namespace RankUniversal.Calendar
noncomputable section
open Denumerable Encodable
open Nat.Partrec (Code)

theorem primitive_reduction {P : ℕ → Prop} (hp : SigmaTwo P) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ n, P n ↔ NonTotal (f n) := by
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
  · exact (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id))
  · intro e
    rw [hp e,NonTotal,ofNat_encode]
    apply exists_congr
    intro a
    rw [Code.eval_curry,hc]
    exact (hd e a).symm

open Primrec Search

def reindex (f : ℕ → ℕ) (g : Predicate) (x : Fin 3 → ℕ) :=
  g (ask (f (index (x 0 + 2))) (x 1) (x 2))

theorem reindex_prim {f : ℕ → ℕ} (hf : Primrec f) {g : Predicate} (hg : Primrec g) :
    Primrec (reindex f g) := by
  have h (i : Fin 3) : Primrec (fun x : Fin 3 → ℕ => x i) :=
    fin_app.comp Primrec.id (const i)
  have hh : Primrec (fun x : Fin 3 → ℕ => ask (f (index (x 0 + 2))) (x 1) (x 2)) := by
    apply fin_assemble
    intro i
    unfold ask
    split_ifs
    · exact hf.comp (index_prim.comp (nat_add.comp (h 0) (const 2)))
    · exact h 1
    · exact h 2
  exact hg.comp hh

theorem reindex_eq (f : ℕ → ℕ) (g : Predicate) (e a t : ℕ) :
    reindex f g (ask e a t) = g (ask (f (index (e+2))) a t) := rfl

theorem reindex_hole (f : ℕ → ℕ) (g : Predicate) (n : ℕ) :
    Hole (reindex f g) (prime n - 2) ↔ Hole g (f n) := by
  simp only [Hole,reindex_eq,Nat.sub_add_cancel (prime_prime n).two_le,index_prime]

def Selects (b : Box Unit) (P : ℕ → Prop) :=
  ∀ n, (b.closed (prime n - 2)).slow.Quiet ↔ P n

theorem selects {P : ℕ → Prop} (hp : SigmaTwo P) :
    ∃ c : Box (Fin 3), Selects (search c) P := by
  obtain ⟨f,hf,he⟩ := primitive_reduction hp
  obtain ⟨c,hc⟩ := Box.realizes_primrec (reindex_prim hf universal_prim)
  refine ⟨c,fun n => ?_⟩
  rw [Machine.slow_quiet,Box.closed_quiet,Search.correct hc,reindex_hole,universal_iff,he]

end
end RankUniversal.Calendar
