import Arithmetic.Rank.Comparisons.RankModRelations
namespace RankLoop.Laws
open Module NCPoly
variable {K : Type*} [Field K] {D Y : Type} [Fintype D] [Fintype Y]
  [DecidableEq D] [DecidableEq Y]

namespace Cut
variable {A : Pair D K} {X : Pair Y K} {n : ℕ} (c : Cut A X n)

def restrict : Hom A X →ₗ[K] Hom A c.W where
  toFun F := ⟨c.C * F.val,fun i => by
    rw [Matrix.mul_assoc,F.property i]
    have he : c.C * c.J * (c.W i * (c.C*F.val)) = c.C * (X i * F.val) := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc c.J,c.map,Matrix.mul_assoc,c.fix]
    rw [c.left,Matrix.one_mul] at he
    exact he.symm⟩
  map_add' F G := by
    apply Subtype.ext
    exact Matrix.mul_add _ F.val G.val
  map_smul' a F := by
    apply Subtype.ext
    exact Matrix.mul_smul c.C a F.val

omit [DecidableEq Y] in
theorem restrict_inj : Function.Injective c.restrict := by
  intro F G h
  have he : c.C * F.val = c.C * G.val := congrArg Subtype.val h
  apply Subtype.ext
  simpa only [c.fix] using congrArg (fun p => c.J*p) he

variable (B : Pair D K)

def includeMap : Hom B c.W →ₗ[K] Hom B X where
  toFun F := ⟨c.J * F.val,fun i => by
    rw [Matrix.mul_assoc,F.property i,←Matrix.mul_assoc,c.map,Matrix.mul_assoc]⟩
  map_add' F G := by
    apply Subtype.ext
    exact Matrix.mul_add _ F.val G.val
  map_smul' a F := by
    apply Subtype.ext
    exact Matrix.mul_smul c.J a F.val

omit [DecidableEq Y] in
theorem include_inj : Function.Injective (c.includeMap B) := by
  intro F G h
  have he : c.J * F.val = c.J * G.val := congrArg Subtype.val h
  apply Subtype.ext
  simpa only [←Matrix.mul_assoc,c.left,Matrix.one_mul] using congrArg (fun m => c.C * m) he

end Cut

theorem relative {A : Pair D K} (B : Pair D K) {R : Theory} (h : Satisfies R A) :
    Relative R A B ↔ Order A B := by
  constructor
  · intro h' r X
    obtain ⟨n,⟨c⟩⟩ := cut A X
    calc
      finrank K (Hom A X) ≤ finrank K (Hom A c.W) :=
        LinearMap.finrank_le_finrank_of_injective c.restrict_inj
      _ ≤ finrank K (Hom B c.W) := h' _ c.W (c.closed R h)
      _ ≤ finrank K (Hom B X) :=
        LinearMap.finrank_le_finrank_of_injective (c.include_inj B)
  · intro h' Y _ _ X _
    exact general h' X

def modular : Theory :=
  {Expr.var 0 * Expr.var 0 * Expr.var 0 - 1, Expr.var 1 * Expr.var 1 - 1}

theorem modular_iff (A : Pair D K) : Satisfies modular A ↔ RankMod.Modular A := by
  simp [Satisfies,modular,RankMod.Modular,pow_succ,sub_eq_zero]

theorem group_order {A : Pair D K} (B : Pair D K) (h : RankMod.Modular A) :
    RankMod.GroupOrder A B ↔ Order A B := by
  rw [←relative B ((modular_iff A).mpr h)]
  simp only [RankMod.GroupOrder,Relative,modular_iff]

end RankLoop.Laws
