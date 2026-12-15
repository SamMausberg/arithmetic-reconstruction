import Arithmetic.Rank.Profiles.RootScheme
import Arithmetic.Rank.Orientation.RigReal

/-!
# Exact realization of a scheme in the positive orientation

A row vertex has a coordinate column at its hub and the prescribed row
coefficients at all data axes. The column vertex uses the dual convention.
All auxiliary components vanish. The row-column product is the bilinear
sum over the data axes, and the reversed product vanishes at distinct hubs.
-/

namespace RankGap.Decoder.Scheme

open Module Transfer Vertex

noncomputable section

variable {I Γ Δ K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq I] (S : Scheme I Γ) (T : Scheme I Δ)
    (X : Γ → End K V) (Y : Δ → End K V)

variable (I K V) in
def realFit : SlotFit I K V (Option I → V) := ⟨Rig.real K V,Rig.real_matches K V⟩

def colQ : V →ₗ[K] (Option I → V) :=
  LinearMap.pi fun i => match i with
    | none => 0
    | some j => Mark.col X (S.tag j)

omit [DecidableEq I] in
@[simp] theorem colQ_none (v : V) : S.colQ X v none = 0 := rfl

omit [DecidableEq I] in
@[simp] theorem colQ_some (i : I) (v : V) :
    S.colQ X v (some i) = Mark.col X (S.tag i) v := rfl

def realCol : Vertex K V (Option I → V) where
  Q := S.colQ X
  L := (Rig.axis K V (some S.hub)).L
  diag := by
    intro v
    change S.colQ X v (some S.hub) = v
    rw [colQ_some,S.hub_tag,Mark.col,Module.End.one_apply]

theorem realCol_aux : (Rig.axis K V none).apart (S.realCol X) :=
  ⟨S.colQ_none X,Rig.axis_off K V (Option.some_ne_none _)⟩

omit [DecidableEq I] in
theorem not_hub {i : I} (h : S.tag i ≠ .base) : i ≠ S.hub :=
  fun e => h ((S.base i).mpr e)

theorem realCol_blank {i : I} (h : S.tag i = .empty) :
    (Rig.axis K V (some i)).apart (S.realCol X) := by
  have ne := S.not_hub (i:=i) (by simp [h])
  constructor
  · intro x
    change S.colQ X x (some i) = 0
    simp [h,Mark.col]
  · exact Rig.axis_off K V (by simp [Ne.symm ne])

theorem realCol_wire {i j : I} (h : Mark.Link (S.tag i) (S.tag j)) :
    (Rig.real K V (.R (some i) (some j))).apart (S.realCol X) := by
  have ne : some i ≠ some j := by simp [S.ne_of_link h]
  have hi := S.not_hub h.first
  rw [Rig.realR K V ne]
  constructor
  · intro x
    change S.colQ X x (some i) + S.colQ X x (some j) = 0
    rw [colQ_some,colQ_some,← LinearMap.add_apply,h.cols,LinearMap.zero_apply]
  · exact Rig.axis_off K V (by simp [Ne.symm hi])

theorem realCol_legal : S.Legal true (realFit I K V) (S.realCol X) := by
  intro z h
  cases h with
  | aux => exact S.realCol_aux X
  | blank _ b => exact S.realCol_blank X b
  | wire _ _ e => exact S.realCol_wire X e

variable [Fintype I]

def rowL : (Option I → V) →ₗ[K] V :=
  ∑ i, Mark.row X (S.tag i) ∘ₗ (Rig.axis K V (some i)).L

theorem rowL_apply (w : Option I → V) : S.rowL X w = ∑ i, Mark.row X (S.tag i) (w (some i)) := by
  rw [rowL,LinearMap.sum_apply]
  rfl

@[simp] theorem rowL_none (v : V) : S.rowL X ((Rig.axis K V none).Q v) = 0 := by
  rw [rowL,LinearMap.sum_apply]
  simp only [LinearMap.comp_apply,Rig.axis_off K V (Option.some_ne_none _),map_zero,
    Finset.sum_const_zero]

@[simp] theorem rowL_some (i : I) (v : V) :
    S.rowL X ((Rig.axis K V (some i)).Q v) = Mark.row X (S.tag i) v := by
  rw [rowL,LinearMap.sum_apply,Fintype.sum_eq_single i]
  · rw [LinearMap.comp_apply,Vertex.diag]
  · intro j ji
    rw [LinearMap.comp_apply,Rig.axis_off K V (show some j ≠ some i by simp [ji]),map_zero]

def realRow : Vertex K V (Option I → V) where
  Q := (Rig.axis K V (some S.hub)).Q
  L := S.rowL X
  diag := by
    intro v
    rw [rowL_some,S.hub_tag,Mark.row,Module.End.one_apply]

theorem realRow_aux : (Rig.axis K V none).apart (S.realRow X) :=
  ⟨Rig.axis_off K V (Ne.symm (Option.some_ne_none _)),S.rowL_none X⟩

theorem realRow_blank {i : I} (h : S.tag i = .empty) :
    (Rig.axis K V (some i)).apart (S.realRow X) := by
  have ne := S.not_hub (i:=i) (by simp [h])
  constructor
  · exact Rig.axis_off K V (by simp [ne])
  · intro x
    simp only [realRow,rowL_some,h,Mark.row,LinearMap.zero_apply]

theorem realRow_wire {i j : I} (h : Mark.Link (S.tag i) (S.tag j)) :
    (Rig.real K V (.C (some i) (some j))).apart (S.realRow X) := by
  have ne : some i ≠ some j := by simp [S.ne_of_link h]
  have hi := S.not_hub h.first
  rw [Rig.realC K V ne]
  constructor
  · exact Rig.axis_off K V (by simp [hi])
  · intro x
    simp only [Rig.column,realRow,LinearMap.sub_apply,map_sub,rowL_some,h.rows,sub_self]

theorem realRow_legal : S.Legal false (realFit I K V) (S.realRow X) := by
  intro z h
  cases h with
  | aux => exact S.realRow_aux X
  | blank _ b => exact S.realRow_blank X b
  | wire _ _ e => exact S.realRow_wire X e

theorem real_product :
    (S.realRow X).L ∘ₗ (T.realCol Y).Q =
      ∑ i, Mark.row X (S.tag i) * Mark.col Y (T.tag i) := by
  apply LinearMap.ext
  intro v
  simp only [realRow,realCol,LinearMap.comp_apply,rowL_apply,colQ_some,LinearMap.sum_apply,
    Module.End.mul_apply]

theorem real_apart (h : S.hub ≠ T.hub)
    (e : ∑ i, Mark.row X (S.tag i) * Mark.col Y (T.tag i) = 0) :
    (S.realRow X).apart (T.realCol Y) := by
  constructor
  · intro x
    rw [← LinearMap.comp_apply,S.real_product T X Y,e,LinearMap.zero_apply]
  · exact Rig.axis_off K V (by simp [Ne.symm h])

end
end RankGap.Decoder.Scheme
