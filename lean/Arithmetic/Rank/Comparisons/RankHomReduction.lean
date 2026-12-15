import Arithmetic.Rank.Comparisons.RankHomEmit

/-!
One primitive-recursive family of binary triples realizes nonhalting as
Hom order, independently of characteristic and coefficient field.
-/
namespace RankHom
open RankUniversal RankUniversal.Graphs RankUniversal.Graphs.Strict Primrec
noncomputable section

namespace Render

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem inputs_prim : Primrec inputs :=
  opt_prim (opt_prim (PR.product list_range list_range))

theorem sides_prim : Primrec sides :=
  plus_prim list_range
    (PR.product (list_range.comp succ) (plus_prim inputs_prim inputs_prim))

theorem target_prim : Primrec target := by
  unfold target RankLinear.cost
  simp only [Fintype.card_fin]
  exact nat_add.comp (nat_mul.comp (snd.comp snd) (succ.comp (fst.comp fst))) (fst.comp snd)

theorem outputs_prim : Primrec outputs :=
  plus_prim (PR.product (list_range.comp (snd.comp snd))
    (plus_prim (sides_prim.comp (fst.comp fst)) (sides_prim.comp (fst.comp fst))))
    (PR.product (list_range.comp target_prim) (inputs_prim.comp (fst.comp fst)))

theorem side_prim : PrimPick sideSym :=
  by
    apply PrimPick.direct (f := graphSym)
      (g := fun _ => replicate ((RankLinear.row ℕ).direct (RankLinear.spare ℕ)))
    · exact PrimPick.graph
    · apply PrimPick.copies (f := fun _ => (RankLinear.row ℕ).direct (RankLinear.spare ℕ))
      apply PrimPick.direct (f := fun _ => RankLinear.row ℕ) (g := fun _ => RankLinear.spare ℕ)
      · exact PrimPick.row _
      · exact PrimPick.spare _

theorem top_prim : PrimPick topSym :=
  by
    have h : PrimPick (fun x : Input => sideSym x.1) :=
      PrimPick.relabel (f := sideSym) (x := Prod.fst) side_prim fst
    apply PrimPick.direct (f := fun x : Input => replicate ((sideSym x.1).direct (sideSym x.1)))
      (g := fun _ => empty XI (ℕ × XI))
    · apply PrimPick.copies (f := fun x : Input => (sideSym x.1).direct (sideSym x.1))
      exact PrimPick.direct (f := fun x : Input => sideSym x.1) (g := fun x => sideSym x.1) h h
    · exact PrimPick.zero Input XI (ℕ × XI)

theorem bot_prim : PrimPick (fun _ : Input => botSym) :=
  by
    apply PrimPick.direct (f := fun _ : Input => empty XI (ℕ × XO))
      (g := fun _ => replicate (unit XI))
    · exact PrimPick.zero _ _ _
    · apply PrimPick.copies (f := fun _ : Input => unit XI)
      exact PrimPick.identity _ _

theorem primitive : Primrec compile :=
  code_prim (inputs_prim.comp (fst.comp fst)) outputs_prim top_prim bot_prim

end Render

def detector : Box Unit := Classical.choose Box.exists_detector
def reduce (e : ℕ) : Code := Render.compile (signal detector e)
theorem reduce_prim : Primrec reduce := Render.primitive.comp (signal_prim _)

theorem reduce_iff (K : Type*) [Field K] (e : ℕ) :
    Dominates K (reduce e) ↔ ¬Halt e :=
  (Render.compiled K _).trans (not_congr (signal_iff K (Classical.choose_spec Box.exists_detector) e))

theorem reduction :
    ∃ f : ℕ → Code, Primrec f ∧ ∀ (K : Type*) [Field K] e,
      Dominates K (f e) ↔ ¬Halt e :=
  ⟨reduce,reduce_prim,reduce_iff⟩

theorem not_re (K : Type*) [Field K] : ¬REPred (Dominates K) :=
  fun h => halt_not_co_re <|
    (re_precompose h reduce_prim.to_comp).of_eq (reduce_iff K)

end
end RankHom
