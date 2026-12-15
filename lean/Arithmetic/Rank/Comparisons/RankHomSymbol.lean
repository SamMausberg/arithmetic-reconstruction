import Arithmetic.Rank.Comparisons.RankHomTransport

/-!
The concrete graph compiler. All labels are sums, products or options
of natural numbers. Arithmetic operations on them will be shown
primitive recursive.
-/
namespace RankHom.Render
open RankUniversal RankUniversal.Graphs RankUniversal.Graphs.Strict
open RankLinear (Selector Index Side)
noncomputable section

set_option synthInstance.maxSize 4096
abbrev XI := Index ℕ
abbrev XS := ℕ ⊕ (ℕ × (XI ⊕ XI))
abbrev XO := XS ⊕ XS
abbrev XJ := (ℕ × XO) ⊕ (ℕ × XI)

def inputs (n : ℕ) : List XI := opt (opt (List.range n ×ˢ List.range n))

def sides (n : ℕ) : List XS :=
  plus (List.range n) (List.range (n+1) ×ˢ plus (inputs n) (inputs n))

def outputs (x : Input) : List XJ :=
  let l := sides x.1.1
  plus (List.range x.2.2 ×ˢ plus l l) (List.range (target x) ×ˢ inputs x.1.1)

def graphSym (s : GraphInput) : Selector XI ℕ :=
  ⟨fun i j => if i = j then some (none,none) else
    if edge s i j then some (some none,some (some (i,j))) else none⟩

def sideSym (s : GraphInput) : Selector XI XS :=
  (graphSym s).direct (replicate ((RankLinear.row ℕ).direct (RankLinear.spare ℕ)))

def topSym (x : Input) : Selector XI XJ :=
  (replicate ((sideSym x.1).direct (sideSym x.1))).direct (empty _ _)

def botSym : Selector XI XJ :=
  (empty _ _).direct (replicate (unit _))

def compile (x : Input) : Code :=
  code (inputs x.1.1) (outputs x) (topSym x) botSym

def inputNames (n : ℕ) : Names (Index (Fin n)) XI (inputs n) :=
  ((Names.fin n).prod (Names.fin n)).option.option

def countNames (n : ℕ) : Names (Fin (RankLinear.cost (Fin n))) ℕ (List.range (n+1)) :=
  by rw [RankLinear.cost,Fintype.card_fin]; exact Names.fin _

def sideNames (n : ℕ) : Names (Side (Fin n)) XS (sides n) :=
  let a := inputNames n
  (Names.fin n).sum ((countNames n).prod (a.sum a))

def outputNames (x : Input) : Names (Block x) XJ (outputs x) :=
  let b := sideNames x.1.1
  ((Names.fin x.2.2).prod (b.sum b)).sum ((Names.fin (target x)).prod (inputNames x.1.1))

theorem input_graph (s : GraphInput) :
    Shows (inputNames s.1) (Names.fin s.1) (RankLinear.graph (Graphs.graph s)) (graphSym s) := by
  classical
  intro i j
  unfold RankLinear.graph graphSym
  change (if i.val = j.val then some (none,none) else if edge s i.val j.val then
    some (some none,some (some (i.val,j.val))) else none) = _
  simp only [Fin.val_inj,edge_iff]
  split_ifs <;> rfl

theorem input_row (n : ℕ) :
    Shows (inputNames n) (inputNames n) (RankLinear.row (Fin n)) (RankLinear.row ℕ) := by
  rintro (_|(_|i)) (_|(_|j)) <;> rfl

theorem input_spare (n : ℕ) :
    Shows (inputNames n) (inputNames n) (RankLinear.spare (Fin n)) (RankLinear.spare ℕ) := by
  rintro (_|(_|i)) (_|(_|j)) <;> rfl

theorem side_correct (s : GraphInput) :
    Shows (inputNames s.1) (sideNames s.1) (RankLinear.block (Graphs.graph s)) (sideSym s) := by
  have h := (input_row s.1).direct (input_spare s.1)
  apply (input_graph s).direct
  rintro ⟨i,j⟩ ⟨k,l⟩
  have hq := (countNames s.1).inj.eq_iff (a := i) (b := k)
  change (if (countNames s.1).f i = (countNames s.1).f k then _ else none) = _
  by_cases hik : i = k <;> simp [hq,hik,Selector.copies]
  exact h j l

theorem top_correct (x : Input) :
    Shows (inputNames x.1.1) (outputNames x) (upperMap x) (topSym x) := by
  have h := side_correct x.1
  exact ((h.direct h).copies x.2.2).direct (Shows.zero _ _)

theorem bot_correct (x : Input) :
    Shows (inputNames x.1.1) (outputNames x) (lowerMap x) botSym :=
  (Shows.zero _ _).direct ((Shows.identity _).copies (target x))

theorem compiled (K : Type*) [Field K] (x : Input) :
    Dominates K (compile x) ↔ ¬Below K x :=
  (rendered K (top_correct x) (bot_correct x)).trans (graph_order K x)

end
end RankHom.Render
