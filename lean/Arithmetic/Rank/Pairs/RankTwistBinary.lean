import Arithmetic.Rank.Pairs.RankTwistCompiler

/-! Integer representatives, support reconstruction and change of coefficients. -/
noncomputable section
namespace RankTwist
open RankLoop RankStar
set_option synthInstance.maxSize 4096

variable {U V D K : Type} [DecidableEq D] [DecidableEq U] [DecidableEq V] [Field K]

theorem frame_binary {M : Pair D ℤ} (h : Orbit.Binary M) (i : Fin 5) (a : D ⊕ D) (b : D) :
    frame M i a b = 0 ∨ frame M i a b = 1 := by
  rcases a with x|x <;> fin_cases i <;> simp [frame,Matrix.one_apply,h 0,h 1]
  all_goals exact (em _).symm

theorem square_binary {M : Pair D ℤ} (h : Orbit.Binary M) (i : Fin 5)
    (a b : Fin 5 × D) : square M i a b = 0 ∨ square M i a b = 1 := by
  cases hr : row a with
  | none => simp [square,pad,hr]
  | some r =>
    by_cases hi : b.1 = i
    · simpa [square,pad,bundle,hr,hi] using frame_binary h i r b.2
    · simp [square,pad,bundle,hr,hi]

theorem output_binary (n : ℕ) (S : RankHom.Support) (t : Fin 3)
    (p q : Tripled (Fin n) (Fin n)) :
    output (RankHom.decode n S) t p q = 0 ∨ output (RankHom.decode n S) t p q = 1 := by
  simp only [output,RankHom.Three.lift,Matrix.of_apply]
  split_ifs <;> try simp
  exact square_binary (binary n S) _ _ _

theorem frame_cast (M : Pair D ℤ) :
    RankHom.cast K (frame M) = frame (RankHom.cast K M) := by
  funext i
  ext (x|x) y <;> fin_cases i <;> simp [RankHom.cast,frame,Matrix.one_apply]

theorem square_cast (M : Pair D ℤ) :
    RankHom.cast K (square M) = square (RankHom.cast K M) := by
  unfold square
  rw [←frame_cast]
  funext i
  ext a b
  cases hr : row a <;> by_cases hb : b.1 = i <;> simp [RankHom.cast,pad,bundle,hr,hb]

theorem output_cast (A : Fin 3 → Matrix V U ℤ) :
    RankHom.cast K (output A) = output (RankHom.cast K A) := by
  rw [output,output,RankHom.Three.lift_cast,square_cast,cast]

end RankTwist
