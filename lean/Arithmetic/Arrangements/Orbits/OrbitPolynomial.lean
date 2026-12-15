import Arithmetic.Arrangements.Orbits.OrbitProbe

/-!
Hom order for a pair implies all matrix-valued noncommutative
polynomial rank inequalities. Arbitrary rectangular coefficient
matrices, and repeated and empty words, are allowed.
-/
noncomputable section
namespace Orbit.Words
open RankLoop RankHom Module LinearMap
variable {K : Type} [Field K] {D ι Y Z : Type}
   [Fintype D] [DecidableEq D] [Fintype ι] [Fintype Y]
   {A : Pair D K} {w : ι → Word} {T : ι → Matrix Y Z K} {r : ℕ}
   (e : space A w T ≃ₗ[K] (Fin r → K)) (B : Pair D K)

theorem read_test (p : RankLoop.Hom B (target e)) (l : Word) :
    readAt e l * p.val = readAt e [] * p.val * value B l := by
  induction l using List.reverseRecOn with
  | nil => rw [nil,Matrix.mul_one]
  | append_singleton l i ih =>
    rw [read_shift,Matrix.mul_assoc,← RankLoop.mem_hom.mp p.property i,←Matrix.mul_assoc,
      ih,append,Matrix.mul_assoc]

def receive : RankLoop.Hom B (target e) →ₗ[K] Null B w T where
  toFun p := ⟨readAt e [] * p.val,by
    apply LinearMap.mem_ker.mpr
    funext ⟨j,z⟩
    rw [obstruction_apply]
    simp only [Function.comp_apply,← read_test e B p,read_column]
    exact congrFun (satisfies A w T (e.symm (fun i => p.val i j)).property) z⟩
  map_add' _ _ := Subtype.ext (Matrix.mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.mul_smul _ _ _)

theorem receive_inj : Function.Injective (receive e B) := by
  intro x y h
  have he : readAt e [] * x.val = readAt e [] * y.val := congrArg Subtype.val h
  refine Subtype.ext (detected e _ _ fun l => ?_)
  rw [read_test e B x l,read_test e B y l,he]

variable {B}
theorem monotone (h : RankLoop.Order A B) : Tests A B := by
  intro ι _ w Y Z _ _ T
  let e := (finBasis K (space A w T)).equivFun
  have hi := LinearMap.finrank_le_finrank_of_injective (transfer_inj e)
  have hj := LinearMap.finrank_le_finrank_of_injective (receive_inj e B)
  have hh : finrank K (Null A w T) ≤ finrank K (Null B w T) :=
    hi.trans ((h _ _).trans hj)
  have ha := (obstruction (value A ∘ w) T).finrank_range_add_finrank_ker
  have hb := (obstruction (value B ∘ w) T).finrank_range_add_finrank_ker
  rw [obstruction_rank] at ha hb
  unfold Null at hh
  omega

end Orbit.Words
