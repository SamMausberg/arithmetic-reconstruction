import Arithmetic.Rank.Comparisons.RankHomBasic

/-! Binary triples of equally sized square matrices, encoded by their supports. -/
namespace RankHom

abbrev Support := List (ℕ × ℕ × ℕ)
abbrev Code := ℕ × Support × Support

def decode (n : ℕ) (L : Support) : Fin 3 → Matrix (Fin n) (Fin n) ℤ :=
  fun t => Matrix.of fun i j => if (t.val,i.val,j.val) ∈ L then 1 else 0

def first (s : Code) := decode s.1 s.2.1
def second (s : Code) := decode s.1 s.2.2

theorem cast_decode (K : Type*) [Field K] (n : ℕ) (L : Support)
    (t : Fin 3) (i j : Fin n) :
    cast K (decode n L) t i j = if (t.val,i.val,j.val) ∈ L then 1 else 0 := by
  simp [cast,decode,apply_ite]

def Dominates (K : Type*) [Field K] (s : Code) : Prop :=
  Order (cast K (first s)) (cast K (second s))

end RankHom
