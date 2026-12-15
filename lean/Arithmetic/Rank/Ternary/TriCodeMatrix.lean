import Arithmetic.Rank.Ternary.TriCodeStack

/-!
# The whole matrix and its two circuits

Syntax occurrences are indexed by an entry address and a position
within its script. This separates equal gates from different occurrences
while their named variables remain shared.
-/
namespace RankUniversal.Graphs.Three
open RankGap.Ternary RankGap.Graph922 Postfix

def positions (s : Instance) := List.range s.2.1 ×ˢ List.range s.2.2.1

def address (p : ℕ × ℕ) := Nat.pair p.1 p.2

def atPos (p : ℕ × ℕ) (n : ℕ) := Nat.pair 0 (Nat.pair (address p) n)

def group (p : ℕ × ℕ) (d : Script) : Program :=
  (List.range d.2.length).map fun n => (atPos p n,d.2.getD n (false,0,0,0))

def instructions (s : Instance) : Program :=
  (positions s).flatMap (fun p => group p (Three.read s p))

def finalLine (b : Bool) (p : ℕ × ℕ) (d : Script) : Line :=
  let w := wire d.1
  (Nat.pair 1 (address p), if b then (true,variableId (switchId none),w,w)
    else (false,w,0,0))

def tests (b : Bool) (s : Instance) : Program :=
  (positions s).map (fun p => finalLine b p (Three.read s p))

def special (t : Switch.Test) : ℕ := Nat.pair 2 ((enum Switch.Test).idxOf t)

def extra : Program :=
  (enum Switch.Test).map fun t =>
    (special t,code switchId (Switch.gates some (.var none) t))

def rawProgram (s : Instance) := instructions s ++ tests false s
def switchProgram (s : Instance) := instructions s ++ (tests true s ++ extra)

section
open Primrec

theorem positions_prim : Primrec positions :=
  PR.product (list_range.comp (fst.comp snd)) (list_range.comp (fst.comp (snd.comp snd)))

theorem address_prim : Primrec address := Primrec₂.natPair.comp fst snd

theorem atPos_prim : Primrec₂ atPos :=
  Primrec₂.mk (Primrec₂.natPair.comp (const 0) (Primrec₂.natPair.comp (address_prim.comp fst) snd))

theorem group_prim : Primrec₂ group :=
  Primrec₂.mk (list_map (list_range.comp (list_length.comp (snd.comp snd)))
    (Primrec₂.mk (pair (atPos_prim.comp (fst.comp fst) snd)
      ((list_getD (false,0,0,0)).comp (snd.comp (snd.comp fst)) snd))))

theorem instructions_prim : Primrec instructions :=
  list_flatMap positions_prim (Primrec₂.mk (group_prim.comp snd (read_prim.comp fst snd)))

theorem finalLine_prim (b : Bool) : Primrec₂ (finalLine b) := by
  apply Primrec₂.mk
  have w : Primrec (fun p : (ℕ × ℕ) × Script => wire p.2.1) := wire_prim.comp (fst.comp snd)
  have k : Primrec (fun p : (ℕ × ℕ) × Script => Nat.pair 1 (address p.1)) :=
    Primrec₂.natPair.comp (const 1) (address_prim.comp fst)
  cases b
  · exact pair k (pair (const false) (pair w (const (0,0))))
  · exact pair k (pair (const true) (pair (const (variableId (switchId none))) (pair w w)))

theorem tests_prim (b : Bool) : Primrec (tests b) :=
  list_map positions_prim (Primrec₂.mk ((finalLine_prim b).comp snd (read_prim.comp fst snd)))

theorem rawProgram_prim : Primrec rawProgram :=
  list_append.comp instructions_prim (tests_prim false)

theorem switchProgram_prim : Primrec switchProgram :=
  list_append.comp instructions_prim (list_append.comp (tests_prim true) (const extra))

end

variable (s : Instance)

abbrev Place := Fin s.2.1 × Fin s.2.2.1
abbrev Pieces := Σ p : Place s, Fin (Arithmetic.rules (matrix s p.1 p.2)).length

def coords (p : Place s) : ℕ × ℕ := (p.1,p.2)

def pieceName (u : Pieces s) := atPos (coords s u.1) u.2
def testName (p : Place s) := Nat.pair 1 (address (coords s p))

def piece (u : Pieces s) : Line :=
  (pieceName s u,code token ((Arithmetic.rules (matrix s u.1.1 u.1.2)).get u.2))

theorem pos_list : Lists (positions s) (coords s) :=
  (Lists.range _).product (Lists.range _)

theorem piece_list : Lists (instructions s) (piece s) := by
  apply (pos_list s).flatMap (T := fun p => Fin (Arithmetic.rules (matrix s p.1 p.2)).length)
    (v := fun p j => piece s ⟨p,j⟩)
  rintro ⟨i,j⟩
  simp only [coords,read_eq,group,script,List.length_map]
  intro x
  rw [List.mem_map]
  constructor
  · rintro ⟨n,hn,rfl⟩
    have hh := List.mem_range.mp hn
    refine ⟨⟨n,hh⟩,?_⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hh]
    rfl
  · rintro ⟨n,rfl⟩
    refine ⟨n,List.mem_range.mpr n.isLt,?_⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem n.isLt]
    rfl

theorem tests_list (b : Bool) : Lists (tests b s)
    (fun p : Place s => (testName s p,code token (if b then Compile.test (matrix s p.1 p.2)
      else Raw.test (matrix s p.1 p.2)))) := by
  have h := (pos_list s).map (fun p => finalLine b p (Three.read s p))
  simp only [coords,read_eq] at h
  cases b <;> exact h

theorem extra_list : Lists extra
    (fun t => (special t,code (token (n := s.1+1))
      (Switch.gates Arithmetic.reg Arithmetic.sw t))) := by
  have a : Lists (enum Switch.Test) (id : Switch.Test → Switch.Test) := by intro t; simp
  have h := a.map (fun t => (special t,code switchId (Switch.gates some (.var none) t)))
  have eq (t : Switch.Test) :
      code switchId (Switch.gates some (.var none) t) =
      code (token (n := s.1+1)) (Switch.gates Arithmetic.reg Arithmetic.sw t) := by
    cases t <;> rfl
  simp only [id,eq] at h
  exact h

end RankUniversal.Graphs.Three
