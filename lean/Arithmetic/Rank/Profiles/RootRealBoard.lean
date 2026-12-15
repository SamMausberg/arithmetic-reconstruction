import Arithmetic.Rank.Profiles.RootReal
import Arithmetic.Rank.Profiles.RootBoard

/-!
# Simultaneous realization of a board

An exact assignment satisfying the checked products gives a valid fitting
on the coordinate space indexed by the anchors.
-/
namespace RankGap.Decoder.Board

open Module Transfer Vertex Scheme

noncomputable section

variable {Γ I U J σ K V : Type*} (B : Board Γ I U J σ)
  [Field K] [AddCommGroup V] [Module K V]
  (X : U → Γ → End K V) (Y : J → Γ → End K V)

theorem separate (u : U) (v : J) : (B.row u).hub ≠ (B.col v).hub := by
  intro h
  have n := B.apartRow u v
  rw [← h,(B.row u).hub_tag] at n
  contradiction

theorem row_spot_ne (i j : σ) : (B.row (B.reader i)).hub ≠ B.spot j := by
  intro h
  have n := (B.row (B.reader i)).hub_tag
  rw [h] at n
  by_cases e : i = j
  · subst j; rw [B.rowRead] at n; contradiction
  · rw [B.rowOff i j e] at n; contradiction

theorem col_spot_ne (i j : σ) : (B.col (B.writer i)).hub ≠ B.spot j := by
  intro h
  have n := (B.col (B.writer i)).hub_tag
  rw [h] at n
  by_cases e : i = j
  · subst j; rw [B.colRead] at n; contradiction
  · rw [B.colOff i j e] at n; contradiction

variable [Fintype I] [DecidableEq I]

def real : Private I U J → Vertex K V (Option I → V)
  | .inl a => Rig.real K V a
  | .inr (.inl u) => (B.row u).realRow (X u)
  | .inr (.inr j) => (B.col j).realCol (Y j)

theorem real_matches (sat : B.Sat X Y) : Matches B.graph (B.real X Y) := by
  classical
  have row (a : RigNode I) (u : U) (h : ¬ ¬ (B.row u).Ban false a) :
      (Rig.real K V a).apart ((B.row u).realRow (X u)) :=
    (B.row u).realRow_legal (X u) a (not_not.mp h)
  have col (a : RigNode I) (v : J) (h : ¬ ¬ (B.col v).Ban true a) :
      (Rig.real K V a).apart ((B.col v).realCol (Y v)) :=
    (B.col v).realCol_legal (Y v) a (not_not.mp h)
  have pair (u : U) (v : J) (h : ¬ ¬ B.check u v) :
      ((B.row u).realRow (X u)).apart ((B.col v).realCol (Y v)) :=
    (B.row u).real_apart (B.col v) (X u) (Y v) (B.separate u v) (sat u v (not_not.mp h))
  rintro (a|u|v) (b|s|t) ne bad
  · exact Rig.real_matches K V a b (fun k => ne (by rw [k])) bad
  · exact (row a s bad).1
  · exact (col a t bad).1
  · exact (row b u bad).2
  · exact (bad (show u ≠ s from fun k => ne (by rw [k]))).elim
  · exact (pair u t bad).1
  · exact (col b v bad).2
  · exact (pair s v bad).2
  · exact (bad (show v ≠ t from fun k => ne (by rw [k]))).elim

variable (K V) in
def spotAxis (i : σ) : Vertex K V (Option I → V) := Rig.axis K V (some (B.spot i))

omit [Fintype I] in
theorem spots_off (i j : σ) (h : i ≠ j) :
    (B.spotAxis K V i).forbids (B.spotAxis K V j) :=
  Rig.axis_off K V (fun e => h (B.spot_inj (Option.some.inj e)))

theorem reader_at (i : σ) (v : V) :
    ((B.row (B.reader i)).realRow (X (B.reader i))).L ((B.spotAxis K V i).Q v) =
      X (B.reader i) (B.output i) v := by
  rw [realRow,spotAxis]
  change (B.row (B.reader i)).rowL (X (B.reader i))
    ((Rig.axis K V (some (B.spot i))).Q v) = _
  rw [rowL_some,B.rowRead]
  rfl

omit [Fintype I] in
theorem writer_at (i : σ) (v : V) :
    (B.spotAxis K V i).L (((B.col (B.writer i)).realCol (Y (B.writer i))).Q v) =
      Y (B.writer i) (B.output i) v := by
  change (B.col (B.writer i)).colQ (Y (B.writer i)) v (some (B.spot i)) = _
  rw [colQ_some,B.colRead]
  rfl

end
end RankGap.Decoder.Board
