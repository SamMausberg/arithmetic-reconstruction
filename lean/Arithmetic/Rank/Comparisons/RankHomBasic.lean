import Arithmetic.Rank.Circuits.TransferRank
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Morphisms and Hom order for the quiver with two vertices and an
arbitrary finite set of arrows, all from the first vertex to the second.
-/
namespace RankHom
open Module
noncomputable section
variable {K : Type*} [Field K] {ι U V W Y : Type} [Fintype U] [Fintype V]
  [Fintype W] [Fintype Y]

def Hom (A : ι → Matrix V U K) (X : ι → Matrix Y W K) :
    Submodule K (Matrix W U K × Matrix Y V K) where
  carrier := {p | ∀ i, p.2 * A i = X i * p.1}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro p q hp hq i
    simpa only [Prod.snd_add,Prod.fst_add,Matrix.add_mul,Matrix.mul_add] using
      congrArg₂ (· + ·) (hp i) (hq i)
  smul_mem' := by
    intro r p hp i
    change (r • p.2) * A i = X i * (r • p.1)
    simpa only [Matrix.smul_mul,Matrix.mul_smul] using
      congrArg (r • ·) (hp i)

omit [Fintype U] [Fintype Y] in
theorem mem_hom {A : ι → Matrix V U K} {X : ι → Matrix Y W K}
    {p : Matrix W U K × Matrix Y V K} :
    p ∈ Hom A X ↔ ∀ i, p.2 * A i = X i * p.1 := Iff.rfl

def Order (A B : ι → Matrix V U K) : Prop :=
  ∀ (r s : ℕ) (X : ι → Matrix (Fin s) (Fin r) K),
    finrank K (Hom A X) ≤ finrank K (Hom B X)

def cast (K : Type*) [Field K] (A : ι → Matrix V U ℤ) : ι → Matrix V U K :=
  fun i => (A i).map (Int.castRingHom K)

end
end RankHom
