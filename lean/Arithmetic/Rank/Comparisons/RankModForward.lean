import Arithmetic.Rank.Comparisons.RankModCut

/-! Passing from the two-loop order to the modular encoding. -/
namespace RankMod
open RankLoop Module
variable {K : Type*} [Field K] {D Y : Type} [Fintype D] [Fintype Y]
  [DecidableEq D] [DecidableEq Y]

omit [Fintype D] [DecidableEq D] in
theorem extend_add (X : Pair Y K) (p q : Matrix Y D K) :
    extend X (p+q) = extend X p + extend X q := by
  simp only [extend,Matrix.mul_add]
  ext x (y|y|y) <;> rfl

omit [Fintype D] [DecidableEq D] in
theorem extend_smul (X : Pair Y K) (p : Matrix Y D K) (a : K) :
    extend X (a • p) = a • extend X p := by
  simp only [extend,Matrix.mul_smul]
  ext x (y|y|y) <;> rfl

namespace Cut
variable {M : Pair D K} {X : Pair Y K} {n : ℕ} (c : Cut M X n) (B : Pair D K)

def includeMap : Hom B c.W →ₗ[K] Hom (encode B) X where
  toFun F := ⟨extend X (c.J * F.val),(extend_iff B X _).mpr (by
    refine ⟨?_,?_,fun i => ?_⟩
    · rw [←Matrix.mul_assoc,c.cube]
    · rw [←Matrix.mul_assoc,c.negative,Matrix.neg_mul]
    · rw [Matrix.mul_assoc,F.property i,←Matrix.mul_assoc,c.map,Matrix.mul_assoc])⟩
  map_add' F G := by
    apply Subtype.ext
    change extend X (c.J * (F.val + G.val)) = _
    rw [Matrix.mul_add,extend_add]
    rfl
  map_smul' a F := by
    apply Subtype.ext
    change extend X (c.J * (a • F.val)) = _
    rw [Matrix.mul_smul,extend_smul]
    rfl

theorem include_inj : Function.Injective (c.includeMap B) := by
  intro F G h
  have he : c.J * F.val = c.J * G.val := congrArg (fun f => first f.val) h
  apply Subtype.ext
  have hh := congrArg (fun m => c.C * m) he
  simpa only [←Matrix.mul_assoc,c.left,Matrix.one_mul] using hh

end Cut

theorem forward {A B : Pair D K} (h : Order A B) :
    Order (encode A) (encode B) := by
  intro r X
  obtain ⟨n,⟨c⟩⟩ := cut A X
  calc
    finrank K (Hom (encode A) X) ≤ finrank K (Hom A c.W) :=
      LinearMap.finrank_le_finrank_of_injective c.restrict_inj
    _ ≤ finrank K (Hom B c.W) := h n c.W
    _ ≤ finrank K (Hom (encode B) X) :=
      LinearMap.finrank_le_finrank_of_injective (c.include_inj B)

end RankMod
