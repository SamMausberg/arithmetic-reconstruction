import Arithmetic.Rank.Circuits.GateRail

/-! A total algorithm for listing the coordinate names with their two registers. -/
namespace RankUniversal.Graphs.Encoder

/-- Unique name, observation flag, and the two registers. -/
abbrev Coord := ℕ × Bool × Register × Register

def rowAxis (r : Rail) : Coord := (Nat.pair 0 r.1,false,r.2,blank)
def colAxis (r : Rail) : Coord := (Nat.pair 1 r.1,false,blank,r.2)

def entry (x y : Lamp) (j : ℕ) : Coord :=
  let t := (sheet x y).getD j (false,none,none)
  (Nat.pair 2 (Nat.pair x.1 (Nat.pair y.1 j)),false,
    (x.1,term false t.2.1),(y.1,term t.1 t.2.2))

def entries (x y : Lamp) : List Coord :=
  (List.range (sheet x y).length).map (entry x y)

def spots (p : ℕ × ℕ) : Coord :=
  let r : Register := ((outputLamp p).1,term false (some p.2))
  (Nat.pair 3 p.1,true,r,r)

def filler (b : Bool) : Coord := (Nat.pair 4 (Encodable.encode b),false,blank,blank)

def axes (C : GateData) : List Coord :=
  (((rails C).map rowAxis ++ (rails C).map colAxis) ++
  ((lamps C).flatMap (fun x => (lamps C).flatMap (entries x)) ++ C.2.1.map spots)) ++
  [false,true].map filler

def names (C : GateData) : List ℕ := (axes C).map Prod.fst

def tag (col : Bool) (x : Lamp) (a : Coord) : Sign :=
  read x (if col then a.2.2.2 else a.2.2.1)

section
open Primrec

theorem rowAxis_prim : Primrec rowAxis :=
  pair (Primrec₂.natPair.comp (const 0) fst) (pair (const false) (pair snd (const blank)))

theorem colAxis_prim : Primrec colAxis :=
  pair (Primrec₂.natPair.comp (const 1) fst) (pair (const false) (pair (const blank) snd))

theorem entry_prim {α : Type*} [Primcodable α] {x y : α → Lamp} {j : α → ℕ}
    (hx : Primrec x) (hy : Primrec y) (hj : Primrec j) :
    Primrec (fun a => entry (x a) (y a) (j a)) := by
  have t := (list_getD (false,none,none)).comp (sheet_prim.comp hx hy) hj
  exact pair (Primrec₂.natPair.comp (const 2)
    (Primrec₂.natPair.comp (fst.comp hx) (Primrec₂.natPair.comp (fst.comp hy) hj)))
    (pair (const false)
      (pair (pair (fst.comp hx) (term_prim.comp (const false) (fst.comp (snd.comp t))))
            (pair (fst.comp hy) (term_prim.comp (fst.comp t) (snd.comp (snd.comp t))))))

theorem entries_prim : Primrec₂ entries := Primrec₂.mk
  (list_map (list_range.comp (list_length.comp (sheet_prim.comp fst snd)))
    (Primrec₂.mk (entry_prim (fst.comp fst) (snd.comp fst) snd)))

theorem spots_prim : Primrec spots := by
  have r : Primrec (fun p : ℕ × ℕ => ((outputLamp p).1,term false (some p.2))) :=
    pair (fst.comp outputLamp_prim) (term_prim.comp (const false) (option_some.comp snd))
  exact pair (Primrec₂.natPair.comp (const 3) fst) (pair (const true) (pair r r))

theorem axes_prim : Primrec axes :=
  list_append.comp (list_append.comp
    (list_append.comp (PR.map rails_prim rowAxis_prim) (PR.map rails_prim colAxis_prim))
    (list_append.comp (list_flatMap lamps_prim (Primrec₂.mk
      (list_flatMap (lamps_prim.comp fst) (Primrec₂.mk (entries_prim.comp (snd.comp fst) snd)))))
      (PR.map (fst.comp snd) spots_prim))) (const _)

theorem names_prim : Primrec names := PR.map axes_prim fst

theorem tag_prim (col : Bool) : Primrec₂ (tag col) := Primrec₂.mk
  (read_prim.comp fst (Primrec.ite (Primrec.eq.comp (const col) (const true))
    (snd.comp (snd.comp (snd.comp snd))) (fst.comp (snd.comp (snd.comp snd)))))

end
end RankUniversal.Graphs.Encoder
