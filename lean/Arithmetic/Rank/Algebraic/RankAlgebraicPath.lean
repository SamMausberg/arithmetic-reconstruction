import Arithmetic.Rank.Algebraic.RankAlgebraicSystem
import Arithmetic.Rank.Algebraic.RankAlgebraicPartial
import Mathlib.Data.Set.Finite.List

/-!
A finite model on the paths of length at most k in the directed
multigraph of M. Every edge has an explicit source and target, and
every vertex has a distinguished loop. The empty path at a vertex
accounts for that vertex's one-dimensional error.
-/
namespace RankAlgebraic.Recurrence
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι] (S : Recurrence ι)

abbrev Edge := Σ i, S.Slot i

def loop (i : ι) : S.Edge := ⟨i,i,⟨0,S.positive i i⟩⟩

def source (i : ι) : List S.Edge → ι
  | [] => i
  | e :: _ => e.1

def follows (i : ι) : List S.Edge → Prop
  | [] => True
  | e :: p => S.source i p = e.2.1 ∧ follows i p

@[ext] structure Path (k : ℕ) where
  tip : ι
  edges : List S.Edge
  valid : S.follows tip edges
  bound : edges.length ≤ k

@[simp] theorem source_append (i : ι) (p : List S.Edge) :
    S.source i (p ++ [S.loop i]) = S.source i p := by
  cases p <;> rfl

theorem follows_append (i : ι) (p : List S.Edge) :
    S.follows i p → S.follows i (p ++ [S.loop i]) := by
  induction p with
  | nil => exact fun _ => ⟨rfl,trivial⟩
  | cons e p ih =>
    rintro ⟨h,h'⟩
    exact ⟨(S.source_append _ _).trans h,ih h'⟩

@[simp] theorem source_loops (i : ι) (r : ℕ) :
    S.source i (List.replicate r (S.loop i)) = i := by
  cases r <;> rfl

theorem follows_loops (i : ι) (r : ℕ) :
    S.follows i (List.replicate r (S.loop i)) := by
  induction r with
  | zero => trivial
  | succ r ih => exact ⟨S.source_loops i r,ih⟩

namespace Path
variable {S} {k : ℕ}

instance : Fintype (S.Path k) := by
  let A := {p : List S.Edge // p.length ≤ k}
  letI : Finite A := (List.finite_length_le S.Edge k).to_subtype
  let f : S.Path k → ι × A := fun x => (x.tip,⟨x.edges,x.bound⟩)
  have hf : Function.Injective f := by
    intro x y h
    exact Path.ext (congrArg Prod.fst h) (congrArg (fun p : ι × A => p.2.val) h)
  letI := Finite.of_injective f hf
  exact Fintype.ofFinite _

def start (p : S.Path k) := S.source p.tip p.edges

def root (S : Recurrence ι) (k : ℕ) (i : ι) : S.Path k := ⟨i,[],trivial,Nat.zero_le _⟩

def stay (S : Recurrence ι) (k : ℕ) (i : ι) (r : Fin (k+1)) : S.Path k :=
  ⟨i,List.replicate r.val (S.loop i),S.follows_loops i r,
    by rw [List.length_replicate]; exact Nat.le_of_lt_succ r.isLt⟩

theorem large [Nonempty ι] (S : Recurrence ι) (k : ℕ) :
    k+1 ≤ Fintype.card (S.Path k) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi : Function.Injective (stay S k i) := by
    intro r t h
    have he := congrArg (fun p => p.edges.length) h
    exact Fin.ext (by simpa [stay] using he)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi

def ready (p : S.Path k) (i : ι) := p.start = i ∧ p.edges.length < k

def addEnd (p : S.Path k) (h : p.edges.length < k) : S.Path k :=
  ⟨p.tip,p.edges ++ [S.loop p.tip],S.follows_append _ _ p.valid,
    by simpa using h⟩

def addFront (i : ι) (a : S.Slot i) (p : S.Path k) (h : p.ready a.1) : S.Path k :=
  ⟨p.tip,⟨i,a⟩ :: p.edges,⟨h.1,p.valid⟩,h.2⟩

@[simp] theorem start_addEnd (p : S.Path k) (h) : (p.addEnd h).start = p.start :=
  S.source_append _ _

@[simp] theorem start_addFront (i : ι) (a : S.Slot i) (p : S.Path k) (h) :
    (addFront i a p h).start = i := rfl

@[simp] theorem ready_addEnd (p : S.Path k) (h) (i : ι) :
    (p.addEnd h).ready i ↔ p.start = i ∧ p.edges.length + 1 < k := by
  rw [ready,start_addEnd]
  simp [addEnd]

@[simp] theorem ready_addFront (i : ι) (a : S.Slot i) (p : S.Path k) (h) :
    (addFront i a p h).ready i ↔ p.edges.length + 1 < k := by
  rw [ready,start_addFront]
  simp [addFront]

def shift (i : ι) (p : S.Path k) :=
  if h : p.ready i then some (p.addEnd h.2) else none

def prepend (i : ι) (a : S.Slot i) (p : S.Path k) :=
  if h : p.ready a.1 then some (addFront i a p h) else none

def keep (i : ι) (p : S.Path k) := if p.start = i then some p else none

end Path
end
end RankAlgebraic.Recurrence
