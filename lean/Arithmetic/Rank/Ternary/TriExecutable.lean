import Arithmetic.Rank.Ternary.TriList
import Arithmetic.Rank.Ternary.TriRawRank

/-!
# Computing the support and the graph

The semantic construction uses a finite set of the letters appearing
in the gates. Here a list traversal supplies exactly those letters and
the same gate reindexing. All code below the interface executes when
the input enumerations and equality tests do. No search over a field
or over assignments is part of graph production.
-/

namespace RankGap.Ternary.Export

open Graph922 NCPoly

instance {α : Type} {β : α → Type} [Enumerated α] [∀ a, Enumerated (β a)] :
    Enumerated (Sigma β) where
  all := (enum α).flatMap fun a => (enum (β a)).map (Sigma.mk a)
  mem := by
    rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨a,in_enum a,List.mem_map_of_mem (in_enum b)⟩

variable {Γ E : Type} (D : Circuit Γ E)

def letters : Atom Γ → List Γ
  | .var i => [i]
  | _ => []

theorem letters_mem (x : Γ) (a : Atom Γ) :
    x ∈ letters a ↔ x ∈ Support.vars a := by
  cases a <;> simp [letters,Support.vars]

variable [Enumerated E] [Fintype E] [DecidableEq Γ]

def gather : List Γ := ((enum E).flatMap fun i =>
  letters (D i).x ++ letters (D i).y ++ letters (D i).z).dedup

theorem gather_mem (x : Γ) : x ∈ gather D ↔ x ∈ Support.used D := by
  simp only [gather,List.mem_dedup,List.mem_flatMap,in_enum,true_and,List.mem_append,
    letters_mem,Support.used,Finset.mem_biUnion,Finset.mem_univ,Support.symbols,Finset.mem_union]

instance : Enumerated (Support.Wire D) where
  all := (gather D).attach.map fun x => ⟨x.val,(gather_mem D x.val).mp x.property⟩
  mem := by
    rintro ⟨x,h⟩
    exact List.mem_map.mpr ⟨⟨x,(gather_mem D x).mpr h⟩,List.mem_attach _ _,rfl⟩

def code : Atom Γ → Atom (Support.Wire D)
  | .zero => .zero
  | .one => .one
  | .var x => if h : x ∈ gather D then .var ⟨x,(gather_mem D x).mp h⟩ else .zero

theorem code_eq (a : Atom Γ) : code D a = Support.shrink D a := by
  cases a with
  | zero | one => rfl
  | var x =>
    by_cases h : x ∈ gather D
    · simp only [code,Support.shrink,dif_pos h,dif_pos ((gather_mem D x).mp h)]
    · simp only [code,Support.shrink,dif_neg h,dif_neg (mt (gather_mem D x).mpr h)]

def trim : Circuit (Support.Wire D) E := fun i =>
  ⟨(D i).op,code D (D i).x,code D (D i).y,code D (D i).z⟩

theorem trim_eq : trim D = Support.small D := by
  funext i
  simp only [trim,Support.small,code_eq]

variable [DecidableEq E]

def table (D : Circuit Γ E) [Enumerated Γ] (x y : Node Γ E) : Bool :=
  decide (x ≠ y ∧ (x,y) ∉ forbidden D ∧ (y,x) ∉ forbidden D)

omit [Fintype E] in
theorem table_spec [Enumerated Γ] (x y : Node Γ E) :
    table D x y = true ↔ (Ternary.graph D).Adj x y := by
  rw [table,decide_eq_true_eq,graph_iff]

def adjacent (x y : Node (Support.Wire D) E) : Bool := table (trim D) x y

theorem adjacent_spec (x y : Node (Support.Wire D) E) :
    adjacent D x y = true ↔ (Ternary.graph (Support.small D)).Adj x y := by
  rw [adjacent,table_spec,trim_eq]

end RankGap.Ternary.Export
