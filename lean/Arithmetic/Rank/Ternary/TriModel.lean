import Arithmetic.Rank.Ternary.TriReal

/-!
# All nonedges in the three-axis model

The audit below covers the literal list of forbidden pairs. In particular
a correction on a primary row has no effect against any reader, and a
correction on an equation column has no effect against any fixed label
or calibration row.
-/
namespace RankGap.Ternary

open Module Transfer

noncomputable section

variable {Γ E K V S : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup S] [Module K S]

namespace Gate

variable (g : Gate Γ) (X : Γ → End K V)

def col (b : V →ₗ[K] S) : Point K V S :=
  match g.op with
  | .add => Point.col (g.y.eval X) (-1) b
  | .mul => Point.col 0 (-(g.y.eval X)) b

theorem col_diag (b : V →ₗ[K] S) : (g.col X b).dot (g.col X b) = 1 := by
  cases h : g.op <;> simp [col,h]

theorem cal_ok (b : V →ₗ[K] S) :
    (Point.row (g.calFirst.eval X) (g.calSecond.eval X) 0).apart (g.col X b) := by
  cases h : g.op <;> simp only [col,h,calFirst,calSecond,Atom.eval] <;>
    apply Point.row_col <;> simp

theorem check_ok (a : S →ₗ[K] V) (b : V →ₗ[K] S) (e : g.residual X + a ∘ₗ b = 0) :
    (Point.row (g.first.eval X) (g.second.eval X) a).apart (g.col X b) := by
  cases h : g.op
  · simp only [col,h,first,second,residual] at e ⊢
    apply Point.row_col
    rw [mul_neg_one,add_comm (g.y.eval X),← sub_eq_add_neg]
    exact e
  · simp only [col,h,first,second,residual] at e ⊢
    apply Point.row_col
    rw [zero_add,mul_neg,← sub_eq_add_neg]
    exact e

end Gate

namespace Model

variable (D : Circuit Γ E) (X : Γ → End K V)
    (α : E → S →ₗ[K] V) (β : E → V →ₗ[K] S)

def atNode : Node Γ E → Point K V S
  | .fixed l => Point.fixed l
  | .master x => Point.row (x.eval X) (x.eval X) 0
  | .reader1 x => Point.reader1 (x.eval X)
  | .reader2 x => Point.reader2 (x.eval X)
  | .primary i => Point.row ((D i).first.eval X) ((D i).second.eval X) (α i)
  | .calibrate i => Point.row ((D i).calFirst.eval X) ((D i).calSecond.eval X) 0
  | .column i => (D i).col X (β i)

theorem diag (a : Node Γ E) :
    (atNode D X α β a).dot (atNode D X α β a) = 1 := by
  cases a <;> simp [atNode,Point.fixed_diag,Gate.col_diag]

def vertices (a : Node Γ E) : Vertex K V (Space V S) :=
  (atNode D X α β a).vertex (diag D X α β a)

set_option maxHeartbeats 900000 in
theorem audit (fixes : ∀ i, (D i).residual X + α i ∘ₗ β i = 0)
    {a b : Node Γ E} (h : Ban D a b) :
    (atNode D X α β a).apart (atNode D X α β b) := by
  cases h with
  | frame _ _ o => exact Point.fixed_apart o
  | read1 _ => exact Point.row_read1 _ _ _
  | read2 _ => exact Point.row_read2 _ _ _
  | main1 _ => exact Point.row_read1 _ _ _
  | main2 _ => exact Point.row_read2 _ _ _
  | cal1 _ => exact Point.row_read1 _ _ _
  | cal2 _ => exact Point.row_read2 _ _ _
  | calibrate i => exact (D i).cal_ok X (β i)
  | check i => exact (D i).check_ok X (α i) (β i) (fixes i)
  | equal12 _ | equal21 _ | pinZero | pinOne | blank1 _ | blank2 _ | free1 _ | free2 _ =>
    simp [atNode,Graph922.slot,Point.apart,Point.dot,Point.fixed,
      Point.scalar,Graph922.data,Point.row,Point.reader1,Point.reader2,Point.col,Atom.eval]
  | plus i e | timesBlank i e | timesFree i e =>
    simp [atNode,Graph922.slot,Point.apart,Point.dot,Point.fixed,
      Point.scalar,Graph922.data,Gate.col,e,Point.col]

theorem fits (fixes : ∀ i, (D i).residual X + α i ∘ₗ β i = 0) :
    Matches (graph D) (vertices D X α β) := by
  apply fits_iff.mpr
  intro x y h
  exact Point.compatible _ _ _ _ (audit D X α β fixes h)

end Model
end
end RankGap.Ternary
