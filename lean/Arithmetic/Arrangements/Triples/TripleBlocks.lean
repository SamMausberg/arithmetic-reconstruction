import Arithmetic.Arrangements.Triples.TripleCut

/-!
The six-block cut for three pairs of subspaces. The column choices are
subspaces of the lower labels. Each row choice is a subspace in the
actual quotient by an upper label. It must contain the image of each
column, equivalently the image of their sum.
-/
noncomputable section
namespace TripleDefect
open Module Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

structure Blocks (L U : Triple K V) where
  columns : Triple K V
  below : Below columns L
  rowA : Submodule K (V ⧸ U.A)
  rowB : Submodule K (V ⧸ U.B)
  rowC : Submodule K (V ⧸ U.C)
  coverA : (total columns).map U.A.mkQ ≤ rowA
  coverB : (total columns).map U.B.mkQ ≤ rowB
  coverC : (total columns).map U.C.mkQ ≤ rowC

variable {L U : Triple K V}

def Blocks.cost (b : Blocks L U) :=
  (dim L.A - dim b.columns.A) + (dim L.B - dim b.columns.B) +
    (dim L.C - dim b.columns.C) + dim b.rowA + dim b.rowB + dim b.rowC

def restrictTo (L : Triple K V) (W : Submodule K V) : Triple K V :=
  ⟨L.A ⊓ W,L.B ⊓ W,L.C ⊓ W⟩

theorem restrict_le (L : Triple K V) (W : Submodule K V) :
    total (restrictTo L W) ≤ W :=
  sup_le inf_le_right (sup_le inf_le_right inf_le_right)

def blocksAt (L U : Triple K V) (W : Submodule K V) : Blocks L U where
  columns := restrictTo L W
  below := ⟨inf_le_left,inf_le_left,inf_le_left⟩
  rowA := W.map U.A.mkQ
  rowB := W.map U.B.mkQ
  rowC := W.map U.C.mkQ
  coverA := map_mono (restrict_le L W)
  coverB := map_mono (restrict_le L W)
  coverC := map_mono (restrict_le L W)

variable [FiniteDimensional K V]

theorem row_dimension (W A : Submodule K V) : dim (W.map A.mkQ) = loss W A := by
  have h := image_size A.mkQ W
  rw [ker_mkQ] at h
  have e := finrank_sup_add_finrank_inf_eq W A
  unfold loss dim
  omega

theorem blocksAt_cost (L U : Triple K V) (W : Submodule K V) :
    (blocksAt L U W).cost = cut L U W := by
  simp only [Blocks.cost,blocksAt,restrictTo,row_dimension,cut,loss]

theorem cut_le_blocks (b : Blocks L U) : cut L U (total b.columns) ≤ b.cost := by
  let W := total b.columns
  have sa := finrank_mono (show b.columns.A ≤ L.A ⊓ W from le_inf b.below.a le_sup_left)
  have sb := finrank_mono (show b.columns.B ≤ L.B ⊓ W from
    le_inf b.below.b (le_sup_left.trans le_sup_right))
  have sc := finrank_mono (show b.columns.C ≤ L.C ⊓ W from
    le_inf b.below.c (le_sup_right.trans le_sup_right))
  have ra : dim (W.map U.A.mkQ) ≤ dim b.rowA := finrank_mono b.coverA
  have rb : dim (W.map U.B.mkQ) ≤ dim b.rowB := finrank_mono b.coverB
  have rc : dim (W.map U.C.mkQ) ≤ dim b.rowC := finrank_mono b.coverC
  rw [row_dimension] at ra rb rc
  change cut L U W ≤ b.cost
  unfold cut Blocks.cost loss dim at *
  omega

def blockCosts (L U : Triple K V) := Set.range (Blocks.cost (L:=L) (U:=U))

/-- Exact agreement of the cut through six blocks with the intermediate
subspace formula. The rank calculation for the pencil is separate. -/
theorem block_identity (h : Below L U) : sInf (blockCosts L U) = sInf (prices L U) := by
  rw [← cut_identity h]
  have e : (cuts L U).Nonempty := ⟨_,⊥,rfl⟩
  obtain ⟨W,hw⟩ := Nat.sInf_mem e
  have hb : IsLeast (blockCosts L U) (sInf (cuts L U)) := by
    refine ⟨⟨blocksAt L U W,(blocksAt_cost _ _ _).trans hw⟩,?_⟩
    rintro _ ⟨b,rfl⟩
    exact (Nat.sInf_le (show cut L U (total b.columns) ∈ cuts L U from
      ⟨_,rfl⟩)).trans (cut_le_blocks b)
  exact hb.csInf_eq

end TripleDefect
