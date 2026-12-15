import Arithmetic.Rank.Pairs.RankTwistRawPrim

/-! Actual support codes for the two slopes of an arbitrary five-frame. -/
noncomputable section
namespace RankStar.Raw
open RankLoop RankHom RankTwist
set_option synthInstance.maxSize 4096

def read (K : Type) [Field K] (n : ℕ) (S : Support) :=
  RankIneq.Pairs.read K n (S,[])

def Valid (K : Type) [Field K] (s : Code) :=
  Complementary (frame (read K s.1 s.2.1)) ∧ Complementary (frame (read K s.1 s.2.2))

def Good (K : Type) [Field K] (s : Code) :=
  Valid K s ∧ RankStar.Dominates (frame (read K s.1 s.2.1)) (frame (read K s.1 s.2.2))

theorem entry (n : ℕ) (S : Support) (i : Fin 2) (p q : Space (Fin n) (Fin n)) :
    (if (i.val,(equiv n p).val,(equiv n q).val) ∈ render n S then (1:ℤ) else 0) =
      build (decode n S) i p q := by
  obtain ⟨⟨a,x⟩,rfl⟩ := (shapes (Fin n)).surjective p
  obtain ⟨⟨b,y⟩,rfl⟩ := (shapes (Fin n)).surjective q
  simp only [equiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (if (i.val,Render.atPos (labels n) (a,x.val),
      Render.atPos (labels n) (b,y.val)) ∈ render n S then 1 else 0) =
        build (decode n S) i (slot a x) (slot b y)
  simp only [listed n S ((names n).mem (a,x)) ((names n).mem (b,y)),lookup]
  rcases RankTwist.binary n S i (slot a x) (slot b y) with h|h <;> simp [h]

variable {D Y K : Type} [Field K]
theorem aligned (K : Type) [Field K] (n : ℕ) (S : Support)
    (i : Fin 2) (p q : Space (Fin n) (Fin n)) :
    read K (size n) (render n S) i (equiv n p) (equiv n q) =
      build (RankHom.cast K (decode n S)) i p q := by
  rw [←RankTwist.cast]
  simp [read,RankIneq.Pairs.read,RankIneq.Triples.sign,RankHom.cast,←entry,apply_ite]

variable [Fintype D] [Fintype Y] [DecidableEq D] [DecidableEq Y]

theorem unit (e : D ≃ Y) {M : Matrix D D K} {N : Matrix Y Y K}
    (h : ∀ p q, N (e p) (e q) = M p q) : IsUnit M ↔ IsUnit N := by
  have he : M = N.submatrix e e := Matrix.ext fun p q => (h p q).symm
  rw [he,Matrix.isUnit_submatrix_equiv]

theorem moves (e : D ≃ Y) {M : Pair D K} {N : Pair Y K}
    (h : ∀ i p q, N i (e p) (e q) = M i p q) : Position M ↔ Position N := by
  unfold Position
  refine and_congr (unit e (h 0)) (and_congr (unit e (h 1)) (and_congr (unit e ?_)
    (and_congr (unit e ?_) (unit e ?_))))
  all_goals intro p q; simp [Matrix.one_apply,h]

theorem affine_moves (e : D ≃ Y) {M : Pair D K} {N : Pair Y K}
    (h : ∀ i p q, N i (e p) (e q) = M i p q)
    (i : Option (Fin 2)) (p q : D) :
    Orbit.Words.affine N i (e p) (e q) = Orbit.Words.affine M i p q := by
  cases i <;> simp [Orbit.Words.affine,Orbit.Words.linearWord,Orbit.Words.value,Matrix.one_apply,h]

theorem position (K : Type) [Field K] (n : ℕ) (S : Support) :
    Position (read K (size n) (render n S)) :=
  (moves (equiv n) (aligned K n S)).mp ((frame_iff _).mp (RankTwist.complementary _))

theorem valid (K : Type) [Field K] (s : Code) : Valid K (compile s) :=
  ⟨(frame_iff _).mpr (position _ _ _),(frame_iff _).mpr (position _ _ _)⟩

theorem transfer (K : Type) [Field K] (s : Code) :
    Good K (compile s) ↔ RankHom.Dominates K s := by
  rw [Good,and_iff_right (valid _ _)]
  simp only [compile]
  rw [RankStar.order _ (position K s.1 s.2.1),
    Orbit.Words.equivalence,←RankHom.order_iff]
  have h := RankHom.move_order (Equiv.refl _) (equiv s.1)
    (affine_moves _ (aligned K s.1 s.2.1)) (affine_moves _ (aligned K s.1 s.2.2))
  apply h.trans
  rw [RankHom.order_iff,←Orbit.Words.equivalence,build_order]
  rfl

end RankStar.Raw
