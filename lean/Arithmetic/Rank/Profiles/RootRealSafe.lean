import Arithmetic.Rank.Profiles.RootRealKernel

/-!
# Simultaneous objective compatibility

At a designated observation the reader and writer have the same
idempotent. Every other observation is blank for that reader and writer.
The anchors outside the observation set have disjoint coordinates.
-/

namespace RankGap.Decoder.Board

open Module Transfer Vertex Scheme Observation

noncomputable section

variable {Γ I U J σ K V : Type*} (B : Board Γ I U J σ)
  [Field K] [AddCommGroup V] [Module K V] [DecidableEq I]
  (X : U → Γ → End K V) (Y : J → Γ → End K V)
  (E : σ → End K V) (idE : ∀ i, E i * E i = E i)
  (hRow : ∀ i, X (B.reader i) (B.output i) = E i)
  (hCol : ∀ i, Y (B.writer i) (B.output i) = E i)

theorem anchor_safe (a : Option I) (h : ∀ i, some (B.spot i) ≠ a) (j : σ) :
    Safe E (B.spotAxis K V) (Rig.axis K V a) j :=
  safe_apart _ _ _ _ ⟨Rig.axis_off K V (h j),Rig.axis_off K V (Ne.symm (h j))⟩

include idE hCol in
theorem writer_safe (i j : σ) :
    Safe E (B.spotAxis K V) ((B.col (B.writer i)).realCol (Y (B.writer i))) j := by
  by_cases e : i = j
  · subst j
    constructor
    · intro v
      exact Rig.axis_off K V (show some (B.col (B.writer i)).hub ≠ some (B.spot i) by
        simp [B.col_spot_ne i i]) v.val
    · intro v
      rw [B.writer_at,hCol,← Module.End.mul_apply,idE]
  · exact safe_apart _ _ _ _
      ((B.col (B.writer i)).realCol_blank (Y (B.writer i)) (B.colOff i j e))

variable [Fintype I]

include hRow in
theorem reader_safe (i j : σ) :
    Safe E (B.spotAxis K V) ((B.row (B.reader i)).realRow (X (B.reader i))) j := by
  by_cases e : i = j
  · subst j
    constructor
    · intro v
      rw [B.reader_at,hRow]
      exact LinearMap.mem_ker.mp v.property
    · intro v
      have off : (B.spotAxis K V i).L
          (((B.row (B.reader i)).realRow (X (B.reader i))).Q v) = 0 :=
        Rig.axis_off K V (show some (B.spot i) ≠ some (B.row (B.reader i)).hub by
          simp [Ne.symm (B.row_spot_ne i i)]) v
      rw [off,map_zero]
  · exact safe_apart _ _ _ _
      ((B.row (B.reader i)).realRow_blank (X (B.reader i)) (B.rowOff i j e))

include idE hRow hCol in
theorem safe (a : Private I U J) (h : B.test a) (j : σ) :
    Safe E (B.spotAxis K V) (B.real X Y a) j := by
  rcases a with (i|i|i|i)|u|v
  · cases i with
    | none => exact B.anchor_safe E none (fun _ => Option.some_ne_none _) j
    | some i =>
      change i ∉ Set.range B.spot at h
      exact B.anchor_safe E (some i) (fun t e => h ⟨t,Option.some.inj e⟩) j
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · change u ∈ Set.range B.reader at h
    obtain ⟨i,rfl⟩ := h
    exact B.reader_safe X E hRow i j
  · change v ∈ Set.range B.writer at h
    obtain ⟨i,rfl⟩ := h
    exact B.writer_safe Y E idE hCol i j

include hRow hCol in
theorem real_hits [Fintype σ] (a : Private I U J) (h : B.test a) :
    (B.real X Y a).zeroPair (objective E idE (B.spotAxis K V) B.spots_off) :=
  hits _ _ _ _ _ (B.safe X Y E idE hRow hCol a h)

end
end RankGap.Decoder.Board
