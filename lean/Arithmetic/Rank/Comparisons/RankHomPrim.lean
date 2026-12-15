import Arithmetic.Rank.Comparisons.RankHomSymbol

/-! Primitive-recursive selectors and arithmetic of their label sets. -/
namespace RankHom.Render
open Primrec RankUniversal.Graphs RankUniversal.Graphs.Strict RankLinear
variable {A B C D : Type} [Primcodable A] [Primcodable B] [Primcodable C] [Primcodable D]

def PrimPick (f : D → Selector A B) :=
  ∀ {E : Type} [Primcodable E] {g : E → D} {i j : E → B},
    Primrec g → Primrec i → Primrec j → Primrec (fun x => (f (g x)).pick (i x) (j x))

namespace PrimPick
variable {f : D → Selector A B} {g : D → Selector A C}

theorem relabel {E : Type} [Primcodable E] (h : PrimPick f) {x : E → D} (hx : Primrec x) :
    PrimPick (fun e => f (x e)) := fun ha => h (hx.comp ha)

theorem direct (h : PrimPick f) (k : PrimPick g) :
    PrimPick (fun d => (f d).direct (g d)) := by
  intro E _ a i j ha hi hj
  let u (x : E) (b : B) : Option (A × A) := Sum.casesOn (j x) (fun b' => (f (a x)).pick b b') (fun _ => none)
  let v (x : E) (c : C) : Option (A × A) := Sum.casesOn (j x) (fun _ => none) (fun c' => (g (a x)).pick c c')
  have hu : Primrec₂ u := Primrec₂.mk (sumCasesOn (hj.comp fst)
    (Primrec₂.mk (h (ha.comp (fst.comp fst)) (snd.comp fst) snd)) (Primrec₂.const none))
  have hv : Primrec₂ v := Primrec₂.mk (sumCasesOn (hj.comp fst)
    (Primrec₂.const none) (Primrec₂.mk (k (ha.comp (fst.comp fst)) (snd.comp fst) snd)))
  apply (sumCasesOn hi hu hv).of_eq
  intro x
  dsimp only [u,v]
  cases i x <;> cases j x <;> rfl

theorem copies (h : PrimPick f) : PrimPick (fun d => replicate (f d)) := by
  intro E _ a i j ha hi hj
  exact Primrec.ite (Primrec.eq.comp (fst.comp hi) (fst.comp hj))
    (h ha (snd.comp hi) (snd.comp hj)) (const none)

theorem zero (D A B : Type) [Primcodable D] [Primcodable A] [Primcodable B] :
    PrimPick (fun _ : D => empty A B) := by
  intro E _ a i j ha hi hj
  exact const none

theorem identity (D A : Type) [Primcodable D] [Primcodable A] :
    PrimPick (fun _ : D => unit A) := by
  intro E _ a i j ha hi hj
  exact option_some.comp (hi.pair hj)

theorem row (D : Type) [Primcodable D] : PrimPick (fun _ : D => RankLinear.row ℕ) := by
  intro E _ a i j ha hi hj
  apply (Primrec.ite (Primrec.eq.comp hi (const (some none)))
    (Primrec.ite (Primrec.eq.comp hj (const none))
      (const (some ((none:XI),(none:XI)))) (option_some.comp (hi.pair hj))) (const none)).of_eq
  intro x
  cases i x with
  | none => rfl
  | some a => cases a <;> cases j x <;> rfl

theorem spare (D : Type) [Primcodable D] : PrimPick (fun _ : D => RankLinear.spare ℕ) := by
  intro E _ a i j ha hi hj
  have p := (Primrec.eq.comp hi (const none)).and (Primrec.eq.comp hj (const none))
  have q := (Primrec.eq.comp hi (const (some none))).and (Primrec.eq.comp hj (const none)).not
  apply (Primrec.ite (p.or q) (const none) (option_some.comp (hi.pair hj))).of_eq
  intro x
  cases i x with
  | none => cases j x <;> rfl
  | some a => cases a <;> cases j x <;> rfl

theorem graph : PrimPick graphSym := by
  intro E _ a i j ha hi hj
  exact Primrec.ite (Primrec.eq.comp hi hj) (const _)
    (Primrec.ite (Primrec.eq.comp (edge_prim ha hi hj) (const true))
      (option_some.comp ((const (some none)).pair (option_some.comp (option_some.comp
        (hi.pair hj))))) (const none))

end PrimPick

theorem plus_prim {l : D → List A} {r : D → List B} (hl : Primrec l) (hr : Primrec r) :
    Primrec (fun d => plus (l d) (r d)) :=
  list_append.comp (PR.map hl sumInl) (PR.map hr sumInr)

theorem opt_prim {l : D → List A} (hl : Primrec l) : Primrec (fun d => opt (l d)) :=
  list_cons.comp (const none) (PR.map hl option_some)

end RankHom.Render
