import Arithmetic.Rank.Ternary.TriCodeBase

/-! Vertices and forbidden pairs for any list of coded binary gates. -/
namespace RankUniversal.Graphs.Three
open RankGap.Ternary RankGap.Graph922

abbrev Vertex := ℕ × ℕ
abbrev Arc := Vertex × Vertex

def fixed (s : Slot) : Vertex := (0,@List.idxOf Slot instBEqOfDecidableEq s (enum Slot))

def vertices (L : Program) : List Vertex :=
  let A := atoms L
  let T := L.map Prod.fst
  (enum Slot).map fixed ++
    (A.map (Prod.mk 1) ++ (A.map (Prod.mk 2) ++ (A.map (Prod.mk 3) ++
    (T.map (Prod.mk 4) ++ (T.map (Prod.mk 5) ++ T.map (Prod.mk 6))))))

abbrev p (i : RankGap.Axis) := fixed (slot (.p i))
abbrev r (i j : RankGap.Axis) := fixed (slot (.r i j))
abbrev c (i j : RankGap.Axis) := fixed (slot (.c i j))

def frameArcs : List Arc :=
  ((enum (Slot × Slot)).filter fun s => orth s.1 s.2).map fun s => (fixed s.1,fixed s.2)

def pins : List Arc := [(p 1,(1,0)),(c 1 0,(1,1))]

def atomArcs (x : ℕ) : List Arc :=
  [(c 1 2,(1,x)),(c 2 1,(1,x)),(p 2,(2,x)),(p 1,(3,x)),
    (c 2 0,(2,x)),(c 1 0,(3,x)),((1,x),(2,x)),((1,x),(3,x))]

def gateArcs (t : Line) : List Arc :=
  let i := t.1
  let x := t.2.2.1
  let y := t.2.2.2.1
  let z := t.2.2.2.2
  let a := if t.2.1 then z else x
  let b := if t.2.1 then x else z
  let d := if t.2.1 then y else 0
  let e := if t.2.1 then 1 else y
  [((4,i),(2,a)),((4,i),(3,b)),((5,i),(2,d)),((5,i),(3,e)),
    ((5,i),(6,i)),((4,i),(6,i))] ++
    (if t.2.1 then [(p 0,(6,i)),(c 0 2,(6,i))] else [(r 2 1,(6,i))])

def arcs (L : Program) : List Arc :=
  frameArcs ++ (pins ++ ((atoms L).flatMap atomArcs ++ L.flatMap gateArcs))

def adj (L : Program) (i j : Vertex) : Bool :=
  decide (i ≠ j ∧ (i,j) ∉ arcs L ∧ (j,i) ∉ arcs L)

def produce (L : Program) := Encoder.render (vertices L) (adj L)

variable {Γ E : Type*} (f : Γ → ℕ) (g : E → ℕ)

def name : Node Γ E → Vertex
  | .fixed s => fixed s
  | .master a => (1,atom f a)
  | .reader1 a => (2,atom f a)
  | .reader2 a => (3,atom f a)
  | .primary i => (4,g i)
  | .calibrate i => (5,g i)
  | .column i => (6,g i)

theorem name_inj (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (name f g) := by
  intro x y
  cases x <;> cases y <;>
    simp [name,fixed,(atom_inj hf).eq_iff,hg.eq_iff]
  exact (List.idxOf_inj (l := enum Slot) (in_enum _) (in_enum _)).mp

theorem listsVertices {L : Program} (ha : Lists (atoms L) (atom f))
    (ht : Lists (L.map Prod.fst) g) : Lists (vertices L) (name f g) := by
  intro x
  have h0 : Lists (enum Slot) (id : Slot → Slot) := by intro s; simp
  simp only [vertices,List.mem_append,(h0.map fixed) x,(ha.map (Prod.mk 1)) x,
    (ha.map (Prod.mk 2)) x,(ha.map (Prod.mk 3)) x,(ht.map (Prod.mk 4)) x,
    (ht.map (Prod.mk 5)) x,(ht.map (Prod.mk 6)) x]
  constructor
  · rintro (⟨s,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.fixed s,rfl⟩
    · exact ⟨.master a,rfl⟩
    · exact ⟨.reader1 a,rfl⟩
    · exact ⟨.reader2 a,rfl⟩
    · exact ⟨.primary i,rfl⟩
    · exact ⟨.calibrate i,rfl⟩
    · exact ⟨.column i,rfl⟩
  · rintro ⟨u,rfl⟩
    cases u
    · exact .inl ⟨_,rfl⟩
    · exact .inr (.inl ⟨_,rfl⟩)
    · exact .inr (.inr (.inl ⟨_,rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨_,rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨_,rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_,rfl⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_,rfl⟩)))))

end RankUniversal.Graphs.Three
