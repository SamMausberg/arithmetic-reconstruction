import Arithmetic.Rank.Ternary.TriGraph

/-!
# Exact and inexact arithmetic in the same upper model

The spare space S is shared between all equations. Only the primary rows
have nonzero spare row maps, and only the equation columns have nonzero
spare columns. Hence the cross-products that see their corrections are
exactly the designated matching.
-/
namespace RankGap.Ternary

open Module Transfer

noncomputable section

variable {Γ E K V S : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup S] [Module K S]

abbrev Space (V S : Type*) := (V × V × V) × S
abbrev Three (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  End K V × End K V × End K V

structure Point (K V S : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup S] [Module K S] where
  l : Three K V
  c : Three K V
  α : S →ₗ[K] V
  β : V →ₗ[K] S

namespace Point

variable (f g : Point K V S)

def dot : End K V :=
  f.l.1 * g.c.1 + f.l.2.1 * g.c.2.1 + f.l.2.2 * g.c.2.2 + f.α ∘ₗ g.β

def apart := f.dot g = 0 ∧ g.dot f = 0

def L : Space V S →ₗ[K] V :=
  (f.l.1.coprod (f.l.2.1.coprod f.l.2.2)).coprod f.α

def Q : V →ₗ[K] Space V S :=
  (f.c.1.prod (f.c.2.1.prod f.c.2.2)).prod f.β

theorem pair : f.L ∘ₗ g.Q = f.dot g := by
  apply LinearMap.ext
  intro v
  simp [L,Q,dot,add_assoc]

def vertex (h : f.dot f = 1) : Vertex K V (Space V S) where
  Q := f.Q
  L := f.L
  diag := by intro v; rw [← LinearMap.comp_apply,pair,h,Module.End.one_apply]

theorem compatible (a : f.dot f = 1) (b : g.dot g = 1) (h : f.apart g) :
    (f.vertex a).apart (g.vertex b) := by
  constructor <;> intro x
  · change f.L (g.Q x) = 0
    rw [← LinearMap.comp_apply,pair,h.1,LinearMap.zero_apply]
  · change g.L (f.Q x) = 0
    rw [← LinearMap.comp_apply,pair,h.2,LinearMap.zero_apply]

def scalar (v : Graph922.Vec) : Three K V := (v.1,v.2.1,v.2.2)

def fixed (l : Graph922.Slot) : Point K V S :=
  ⟨scalar (Graph922.data l).2,scalar (Graph922.data l).1,0,0⟩

theorem fixed_dot (l m : Graph922.Slot) :
    (fixed l : Point K V S).dot (fixed m) =
      ((Graph922.dot (Graph922.data l).2 (Graph922.data m).1 : ℤ) : End K V) := by
  simp [fixed,scalar,dot,Graph922.dot]

theorem fixed_diag (l : Graph922.Slot) : (fixed l : Point K V S).dot (fixed l) = 1 := by
  rw [fixed_dot,Graph922.Chart.data_diag,Int.cast_one]

theorem fixed_apart {l m : Graph922.Slot} (h : Graph922.orth l m = true) :
    (fixed l : Point K V S).apart (fixed m) := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  rw [apart,fixed_dot,fixed_dot,a,b,Int.cast_zero]
  exact ⟨rfl,rfl⟩

def row (x y : End K V) (a : S →ₗ[K] V) : Point K V S :=
  ⟨(1,x,y),(1,0,0),a,0⟩

def col (x y : End K V) (b : V →ₗ[K] S) : Point K V S :=
  ⟨(0,1,0),(x,1,y),0,b⟩

def reader1 (x : End K V) : Point K V S := col (-x) 0 0

def reader2 (x : End K V) : Point K V S :=
  ⟨(0,0,1),(-x,0,1),0,0⟩

@[simp] theorem row_diag (x y : End K V) (a : S →ₗ[K] V) :
    (row x y a).dot (row x y a) = 1 := by simp [row,dot]

@[simp] theorem col_diag (x y : End K V) (b : V →ₗ[K] S) :
    (col x y b).dot (col x y b) = 1 := by simp [col,dot]

@[simp] theorem read1_diag (x : End K V) : (reader1 x : Point K V S).dot (reader1 x) = 1 :=
  col_diag _ _ _

@[simp] theorem read2_diag (x : End K V) : (reader2 x : Point K V S).dot (reader2 x) = 1 := by
  simp [reader2,dot]

theorem row_read1 (x y : End K V) (a : S →ₗ[K] V) :
    (row x y a).apart (reader1 x) := by simp [apart,row,reader1,col,dot]

theorem row_read2 (x y : End K V) (a : S →ₗ[K] V) :
    (row x y a).apart (reader2 y) := by simp [apart,row,reader2,dot]

theorem row_col (x y z w : End K V) (a : S →ₗ[K] V) (b : V →ₗ[K] S)
    (e : z+x+y*w+a ∘ₗ b = 0) : (row x y a).apart (col z w b) := by
  simp [apart,row,col,dot,e]

end Point

/-- A rank bound is exactly the size of an available correction channel. -/
theorem correction [FiniteDimensional K V] [FiniteDimensional K S] (f : End K V)
    (h : rk f ≤ finrank K S) :
    ∃ a : S →ₗ[K] V, ∃ b : V →ₗ[K] S, f + a ∘ₗ b = 0 := by
  let A := LinearMap.range f
  let P := Fin (finrank K S - rk f) → K
  have dim : finrank K S = finrank K (A × P) := by
    rw [finrank_prod,finrank_pi,Fintype.card_fin]
    change finrank K S = rk f + (finrank K S - rk f)
    omega
  let e := LinearEquiv.ofFinrankEq _ _ dim
  let q : V →ₗ[K] (A × P) := f.rangeRestrict.prod 0
  let l := -A.subtype ∘ₗ LinearMap.fst K A P
  refine ⟨l ∘ₗ e.toLinearMap,e.symm.toLinearMap ∘ₗ q,?_⟩
  apply LinearMap.ext
  intro v
  simp [l,q,A]

end
end RankGap.Ternary
