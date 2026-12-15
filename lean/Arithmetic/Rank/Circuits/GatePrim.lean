import Mathlib.Computability.Primrec

/-! Elementary primitive recursive operations used by the finite graph compiler. -/

namespace RankUniversal.Graphs.PR
open Primrec

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem member [DecidableEq β] {u : α → β} {l : α → List β}
    (hu : Primrec u) (hl : Primrec l) : PrimrecPred (fun a => u a ∈ l a) :=
  (nat_lt.comp (list_idxOf.comp hu hl) (list_length.comp hl)).of_eq
    (fun _ => List.idxOf_lt_length_iff)

theorem dedup [DecidableEq α] : Primrec (@List.dedup α _) := by
  let F := fun (_a : List α) (v : α × List α) =>
    if v.1 ∈ v.2 then v.2 else v.1 :: v.2
  have h : Primrec₂ F := by
    apply Primrec₂.mk
    exact Primrec.ite (member (fst.comp snd) (snd.comp snd)) (snd.comp snd)
      (list_cons.comp (fst.comp snd) (snd.comp snd))
  apply (list_foldr .id (const []) h).of_eq
  intro l
  change (l.foldr (fun x z => if x ∈ z then z else x :: z) []) = l.dedup
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,ih,List.dedup_cons]; simp

theorem map {l : α → List β} {f : β → γ} (hl : Primrec l) (hf : Primrec f) :
    Primrec (fun a => (l a).map f) :=
  list_map hl (Primrec₂.mk (hf.comp snd))

theorem bind {l : α → List β} {f : β → List γ} (hl : Primrec l) (hf : Primrec f) :
    Primrec (fun a => (l a).flatMap f) :=
  list_flatMap hl (Primrec₂.mk (hf.comp snd))

theorem product {l : α → List β} {m : α → List γ} (hl : Primrec l) (hm : Primrec m) :
    Primrec (fun a => l a ×ˢ m a) := by
  apply list_flatMap (g := fun a b => (m a).map (Prod.mk b)) hl
  apply Primrec₂.mk
  exact list_map (hm.comp fst) (Primrec₂.mk (pair (snd.comp fst) snd))

theorem singleton {f : α → β} (hf : Primrec f) : Primrec (fun a => [f a]) :=
  list_cons.comp hf (const [])

theorem filter {l : α → List β} {p : α → β → Bool}
    (hl : Primrec l) (hp : Primrec₂ p) : Primrec (fun a => (l a).filter (p a)) := by
  apply (listFilterMap (g := fun a b => bif p a b then some b else none) hl
    (Primrec₂.mk (Primrec.cond (hp.comp fst snd) (option_some.comp snd) (const none)))).of_eq
  intro a
  rw [← List.filterMap_eq_filter]
  congr 1
  funext b
  cases he : p a b <;> simp [he,Option.guard]

theorem fixed {ι : Type*} (S : List ι) {f : α → ι → List β}
    (h : ∀ i, Primrec (fun a => f a i)) : Primrec (fun a => S.flatMap (f a)) := by
  induction S with
  | nil => exact const []
  | cons i s ih => exact list_append.comp (h i) ih

theorem fixedMap {ι : Type*} (S : List ι) {f : α → ι → β}
    (h : ∀ i, Primrec (fun a => f a i)) : Primrec (fun a => S.map (f a)) := by
  induction S with
  | nil => exact const []
  | cons i s ih => exact list_cons.comp (h i) ih

end RankUniversal.Graphs.PR
