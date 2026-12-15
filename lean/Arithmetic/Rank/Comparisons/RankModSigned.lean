import Arithmetic.Rank.Comparisons.RankModOrder

/-! Integral coefficients in {0,1} for the two-loop encoding and
{−1,0,1} for its modular extension, independent of characteristic. -/
namespace RankLoop

theorem binary (n : ℕ) (L : RankHom.Support) :
    ∀ t a b, embed (RankHom.decode n L) t a b = 0 ∨ embed (RankHom.decode n L) t a b = 1 := by
  intro t a b
  rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
  · simp only [embed_zero,shift,Matrix.of_apply]
    split_ifs <;> simp
  · rcases a with ⟨a,u|v⟩ <;> rcases b with ⟨b,w|y⟩ <;>
      simp only [embed_one,read,Matrix.of_apply,RankHom.decode] <;> split_ifs <;> simp

end RankLoop

namespace RankMod
open RankLoop
variable {K : Type*} [Field K] {D : Type} [DecidableEq D]

theorem cast_encode (M : Pair D ℤ) : RankHom.cast K (encode M) = encode (RankHom.cast K M) := by
  funext t
  rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
  · ext (i|i|i) (j|j|j) <;>
      simp [RankHom.cast,cycle,box,col,line,Matrix.one_apply]
  · ext (i|i|i) (j|j|j) <;>
      simp [RankHom.cast,flip,box,col,line,Matrix.one_apply]

theorem signed (n : ℕ) (L : RankHom.Support) :
    ∀ t a b, let z := encode (embed (RankHom.decode n L)) t a b
             z = -1 ∨ z = 0 ∨ z = 1 := by
  let M := embed (RankHom.decode n L)
  have hs (i j) : ((1 + M 0) i j) = 0 ∨ ((1 + M 0) i j) = 1 := by
    by_cases h : i = j
    · subst j
      simp [M,shift]
    · simpa [Matrix.one_apply,h] using binary n L 0 i j
  intro t a b
  change encode M t a b = -1 ∨ encode M t a b = 0 ∨ encode M t a b = 1
  rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
  · rcases a with i|i|i <;> rcases b with j|j|j <;>
      simp [cycle,box,col,line,Matrix.one_apply] <;> split_ifs <;> simp <;> tauto
  · rcases a with i|i|i <;> rcases b with j|j|j
    · simp [flip,box,col,line,Matrix.one_apply]; split_ifs <;> simp <;> tauto
    · exact Or.inr (binary n L 1 i j)
    · exact Or.inr (hs i j)
    all_goals simp [flip,box,col,line,Matrix.one_apply] <;> split_ifs <;> simp <;> tauto

theorem cast_all {U V : Type} [DecidableEq U] [DecidableEq V]
    (A : Fin 3 → Matrix V U ℤ) :
    RankHom.cast K (encode (embed A)) = encode (embed (RankHom.cast K A)) := by
  rw [cast_encode,cast_embed]

end RankMod
