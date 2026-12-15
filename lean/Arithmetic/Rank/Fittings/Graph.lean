import Arithmetic.Rank.Fittings.Structured

/-!
The 922-vertex graph.  The same node and nonedge lists used in the definition
of a fitting are exported by GraphDump.lean.  Their normalized JSON is compared
byte for byte with the independently generated graph.
-/

namespace RankGap.Graph922

open RankGap Letter

class Enumerated (α : Type) where
  all : List α
  mem : ∀ x : α, x ∈ all

abbrev enum (α : Type) [Enumerated α] : List α := Enumerated.all

@[simp] theorem in_enum {α : Type} [Enumerated α] (x : α) : x ∈ enum α := Enumerated.mem x

instance (n : ℕ) : Enumerated (Fin n) := ⟨List.finRange n, List.mem_finRange⟩
instance : Enumerated Bool := ⟨[false, true], by decide⟩

instance {α β : Type} [Enumerated α] [Enumerated β] : Enumerated (α × β) where
  all := List.product (enum α) (enum β)
  mem := by rintro ⟨a,b⟩; exact List.mem_product.mpr ⟨in_enum a, in_enum b⟩

instance {α β : Type} [Enumerated α] [Enumerated β] : Enumerated (α ⊕ β) where
  all := (enum α).map Sum.inl ++ (enum β).map Sum.inr
  mem := by
    rintro (a|b)
    · exact List.mem_append.mpr (.inl (List.mem_map_of_mem (in_enum a)))
    · exact List.mem_append.mpr (.inr (List.mem_map_of_mem (in_enum b)))

inductive Body
  | b1 | b2 | b3 | c12 | c13 | c21 | c23 | c31 | c32
  | r12 | r13 | r21 | r23 | r31 | r32
  | t12 | t13 | t21 | t23 | t31 | t32 | u
  deriving DecidableEq, Repr

open Body

instance : Enumerated Body where
  all := [b1,b2,b3,c12,c13,c21,c23,c31,c32,r12,r13,r21,r23,r31,r32,t12,t13,t21,t23,t31,t32,u]
  mem := by intro x; cases x <;> decide

abbrev Slot := Axis ⊕ Body
abbrev Vec := ℤ × ℤ × ℤ

def data : Slot → Vec × Vec
  | .inl i => let e := ![(1,0,0),(0,1,0),(0,0,1)] i; (e,e)
  | .inr b1 => ((1,0,0),(1,1,1))
  | .inr b2 => ((0,1,0),(1,1,1))
  | .inr b3 => ((0,0,1),(1,1,1))
  | .inr c12 => ((1,-1,0),(1,0,0))
  | .inr c13 => ((1,0,-1),(1,0,0))
  | .inr c21 => ((-1,1,0),(0,1,0))
  | .inr c23 => ((0,1,-1),(0,1,0))
  | .inr c31 => ((-1,0,1),(0,0,1))
  | .inr c32 => ((0,-1,1),(0,0,1))
  | .inr r12 => ((1,0,0),(1,1,0))
  | .inr r13 => ((1,0,0),(1,0,1))
  | .inr r21 => ((0,1,0),(1,1,0))
  | .inr r23 => ((0,1,0),(0,1,1))
  | .inr r31 => ((0,0,1),(1,0,1))
  | .inr r32 => ((0,0,1),(0,1,1))
  | .inr t12 => ((1,-1,0),(1,0,1))
  | .inr t13 => ((1,0,-1),(1,1,0))
  | .inr t21 => ((-1,1,0),(0,1,1))
  | .inr t23 => ((0,1,-1),(1,1,0))
  | .inr t31 => ((-1,0,1),(0,1,1))
  | .inr t32 => ((0,-1,1),(1,0,1))
  | .inr u => ((1,1,-1),(1,1,1))

def dot (x y : Vec) := x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

def orth (l m : Slot) : Bool :=
  decide (dot (data l).2 (data m).1 = 0 ∧ dot (data m).2 (data l).1 = 0)

def slot : Label → Slot
  | .p i => .inl i
  | .b i => .inr (![b1,b2,b3] i)
  | .c i j => .inr (![![b1,c12,c13], ![c21,b2,c23], ![c31,c32,b3]] i j)
  | .r i j => .inr (![![b1,r12,r13], ![r21,b2,r23], ![r31,r32,b3]] i j)
  | .t i j => .inr (![![b1,t12,t13], ![t21,b2,t23], ![t31,t32,b3]] i j)
  | .u => .inr u

inductive Side | x | y | z deriving DecidableEq, Repr

inductive Key
  | x1 | xA | xC | xD | xT | xG
  | yA | yC | yD | yT
  | zA | zC | zD | zT | zE | zF | zG | zH
  deriving DecidableEq, Repr

open Key

instance : Enumerated Key where
  all := [x1,xA,xC,xD,xT,xG,yA,yC,yD,yT,zA,zC,zD,zT,zE,zF,zG,zH]
  mem := by intro x; cases x <;> decide

def side : Key → Side
  | x1 | xA | xC | xD | xT | xG => .x
  | yA | yC | yD | yT => .y
  | _ => .z

def letter : Key → Letter
  | x1 => ref
  | xA | yA | zA => A
  | xC | yC | zC => C
  | xD | yD | zD => D
  | xT | yT | zT => T
  | xG | zG => G
  | zE => E
  | zF => F
  | zH => H

def keyX : Letter → Key
  | ref => x1 | C => xC | D => xD | T => xT | G => xG | _ => xA
def keyY : Letter → Key
  | C => yC | D => yD | T => yT | _ => yA
def keyZ : Letter → Key
  | C => zC | D => zD | T => zT | G => zG | E => zE | F => zF | H => zH | _ => zA

inductive Case
  | a1a | c1c | t1t | d1d | iaa | icc | itt | idd | aad
  | ate | tde | cdh | dch | acf | cag | g1g | grf
  deriving DecidableEq, Repr

open Case

instance : Enumerated Case where
  all := [a1a,c1c,t1t,d1d,iaa,icc,itt,idd,aad,ate,tde,cdh,dch,acf,cag,g1g,grf]
  mem := by intro x; cases x <;> decide

def triple : Case → Letter × Letter × Letter
  | a1a => (A,ref,A) | c1c => (C,ref,C) | t1t => (T,ref,T) | d1d => (D,ref,D)
  | iaa => (ref,A,A) | icc => (ref,C,C) | itt => (ref,T,T) | idd => (ref,D,D)
  | aad => (A,A,D) | ate => (A,T,E) | tde => (T,D,E) | cdh => (C,D,H)
  | dch => (D,C,H) | acf => (A,C,F) | cag => (C,A,G) | g1g => (G,ref,G)
  | grf => (G,R,F)

abbrev Coord := Four × Bool

inductive Node
  | w (a : Coord)
  | arm (a : Key × Body × Bool)
  | fine (a : Bool × Bool × Body)
  | test (a : Case × Bool)
  deriving DecidableEq, Repr

open Node

instance : Enumerated Node where
  all := (enum _).map w ++ (enum _).map arm ++ (enum _).map fine ++ (enum _).map test
  mem := by intro x; cases x <;> simp

instance : Fintype Body := Fintype.ofList (enum _) in_enum
instance : Fintype Key := Fintype.ofList (enum _) in_enum
instance : Fintype Case := Fintype.ofList (enum _) in_enum

def nodeEquiv :
    (Coord ⊕ (Key × Body × Bool) ⊕ (Bool × Bool × Body) ⊕ (Case × Bool)) ≃ Node where
  toFun := Sum.elim w (Sum.elim arm (Sum.elim fine test))
  invFun
    | .w a => .inl a
    | .arm a => .inr (.inl a)
    | .fine a => .inr (.inr (.inl a))
    | .test a => .inr (.inr (.inr a))
  left_inv := by rintro (a|a|a|a) <;> rfl
  right_inv := by intro x; cases x <;> rfl

instance : Fintype Node := Fintype.ofEquiv _ nodeEquiv

theorem node_count : Fintype.card Node = 922 := by
  rw [← Fintype.card_congr nodeEquiv]
  simp only [Coord, Four, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, show Fintype.card Body = 22 by decide,
    show Fintype.card Key = 18 by decide, show Fintype.card Case = 17 by decide]

def axisAt : Side → Axis → Four
  | .x => ![0,3,1]
  | .y => ![1,3,2]
  | .z => ![0,2,3]

def exterior : Side → Four
  | .x => 2 | .y => 0 | .z => 1

def ord (k : Key) (l : Slot) (h : Bool) : Node :=
  match l with
  | .inl i => w (axisAt (side k) i, h)
  | .inr b => arm (k,b,h)

def target (flip h : Bool) := if flip then !h else h

def subaxis (flip h : Bool) : Axis → Coord :=
  ![(1,h), (3,false), (2,target flip h)]

def other (flip h : Bool) : Fin 5 → Coord :=
  ![(0,false),(0,true),(1,!h),(2,!(target flip h)),(3,true)]

def tiny (flip h : Bool) (l : Slot) : Node :=
  match l with
  | .inl i => w (subaxis flip h i)
  | .inr b => fine (flip,h,b)

def selX (i : Letter) (h : Bool) := arm (keyX i, u, h)
def selZ (i : Letter) (h : Bool) := arm (keyZ i, u, h)
def selY (i : Letter) (h : Bool) :=
  match i with
  | ref => fine (false,h,u)
  | R => fine (true,h,u)
  | _ => arm (keyY i,u,h)

/-- Each active rule prescribes one undirected nonedge. Some are repeated. -/
inductive Rule
  | anchors (a : Coord × Coord)
  | twin (a : Key × Slot)
  | inside (a : Key × Slot × Slot × Bool × Bool)
  | outside (a : Key × Slot × Bool × Bool)
  | small (a : Bool × Bool × Slot × Slot)
  | smallOut (a : Bool × Bool × Slot × Fin 5)
  | testTwin (t : Case)
  | aux (a : Case × Bool × Bool)
  | x (a : Case × Bool × Bool)
  | y (a : Case × Bool × Bool)
  | z (a : Case × Bool × Bool)

open Rule

instance : Enumerated Rule where
  all :=
    (enum _).map anchors ++ (enum _).map twin ++ (enum _).map inside ++
    (enum _).map outside ++ (enum _).map small ++ (enum _).map smallOut ++
    (enum _).map testTwin ++ (enum _).map aux ++ (enum _).map x ++
    (enum _).map y ++ (enum _).map z
  mem := by intro r; cases r <;> simp

def Rule.active : Rule → Bool
  | .anchors (i,j) => decide (i ≠ j)
  | .inside (_,l,m,_,_) => orth l m
  | .small (_,_,l,m) => orth l m
  | _ => true

def Rule.ends : Rule → Node × Node
  | .anchors (i,j) => (w i,w j)
  | .twin (k,l) => (ord k l false, ord k l true)
  | .inside (k,l,m,a,b) => (ord k l a, ord k m b)
  | .outside (k,l,a,b) => (ord k l a, w (exterior (side k),b))
  | .small (f,h,l,m) => (tiny f h l, tiny f h m)
  | .smallOut (f,h,l,i) => (tiny f h l, w (other f h i))
  | .testTwin t => (test (t,false),test (t,true))
  | .aux (t,a,b) => (test (t,a), w (3,b))
  | .x (t,a,b) => (test (t,a), selX (triple t).1 b)
  | .y (t,a,b) => (test (t,a), selY (triple t).2.1 b)
  | .z (t,a,b) => (test (t,a), selZ (triple t).2.2 b)

def constraints : List (Node × Node) := ((enum Rule).filter Rule.active).map Rule.ends

theorem constraint_iff (i j : Node) :
    (i,j) ∈ constraints ↔ ∃ r : Rule, r.active = true ∧ r.ends = (i,j) := by
  simp [constraints]

def Nonedge (i j : Node) := (i,j) ∈ constraints ∨ (j,i) ∈ constraints

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def Fitting (v : Node → Vertex K V W) : Prop :=
  ∀ r : Rule, r.active = true → (v r.ends.1).apart (v r.ends.2)

theorem fitting_iff (v : Node → Vertex K V W) :
    Fitting v ↔ ∀ i j, Nonedge i j → (v i).forbids (v j) := by
  constructor
  · intro fit i j h
    rcases h with hij | hji
    · obtain ⟨r, on', id⟩ := (constraint_iff i j).mp hij
      have hv := fit r on'
      rw [id] at hv
      exact hv.1
    · obtain ⟨r, on', id⟩ := (constraint_iff j i).mp hji
      have hv := fit r on'
      rw [id] at hv
      exact hv.2
  · intro fit r on'
    have h := (constraint_iff r.ends.1 r.ends.2).mpr ⟨r, on', rfl⟩
    exact ⟨fit _ _ (.inl h), fit _ _ (.inr h)⟩

end RankGap.Graph922
