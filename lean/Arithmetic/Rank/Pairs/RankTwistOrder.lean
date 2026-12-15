import Arithmetic.Rank.Pairs.RankTwistRecover
import Arithmetic.Rank.Pairs.RankTwistExpressions

/-! Equivalence of the four tests, including complementary-only probes. -/
noncomputable section
namespace RankTwist
open Matrix RankLoop RankHom Orbit
open scoped Kronecker

variable {K D Y : Type} [Field K] [Fintype D] [DecidableEq D] [Fintype Y]

theorem eval_sample (M : Pair D K) :
    NCPoly.eval M ∘ (sample NCPoly.Expr.var) = sample M := by
  funext i
  fin_cases i <;> simp [sample,f,g,j]

theorem sample_rank {M : Pair D K} (hm : Radical.Relations M)
    (T : Fin 3 → Matrix Y Y K) :
    (pencil (sample (twist M)) T).rank =
      (coeff K * coeff K).rank * (pencil (Radical.pull M) T).rank := by
  let e := Equiv.prodAssoc (Fin 3) D Y
  have he : Matrix.reindex e e (pencil (sample (twist M)) T) =
      (coeff K * coeff K) ⊗ₖ pencil (Radical.pull M) T := by
    ext ⟨i,x,y⟩ ⟨j,u,z⟩
    change pencil (sample (twist M)) T ((i,x),y) ((j,u),z) = _
    simp only [pencil,Matrix.of_apply,recovered hm,Matrix.kroneckerMap_apply,
      Finset.mul_sum,mul_assoc]
  rw [←Matrix.rank_reindex e e,he,RankRatio.kron_rank]

theorem pull_order {M N : Pair D K} (hm : Radical.Relations M) (hn : Radical.Relations N)
    (h : RankLoop.Order (twist M) (twist N)) :
    RankHom.Order (Radical.pull M) (Radical.pull N) := by
  have hd := Words.poly_order (sample NCPoly.Expr.var) h
  rw [eval_sample,eval_sample,order_iff,square_tests] at hd
  rw [order_iff,square_tests]
  intro n T
  have ht := hd n T
  rw [sample_rank hm,sample_rank hn] at ht
  exact le_of_mul_le_mul_left ht (coeff_pos K)

variable {U V : Type} [DecidableEq U] [DecidableEq V] [Fintype U] [Fintype V]
  (A B : Fin 3 → Matrix V U K)

omit [DecidableEq V] in
theorem radical : Radical.Relations (Radical.encode A) :=
  ⟨Radical.commute A,Radical.cube A⟩

theorem build_order : RankLoop.Order (build A) (build B) ↔ RankHom.Order A B := by
  refine ⟨fun h => (order_iff _ _).mpr ?_,fun h => forward (Radical.forward h)⟩
  have ht := (order_iff _ _).mp (pull_order (radical A) (radical B) h)
  intro Y Z _ _ T
  rw [←Radical.recovered B,←Radical.recovered A]
  have hw (C : Fin 3 → Matrix V U K) :
      Words.value (Radical.encode C) ∘ Radical.word = Radical.pull (Radical.encode C) := by
    funext i; simp [Words.value,Radical.word,Radical.pull]
  rw [hw,hw]
  exact ht _ _ T

theorem complementary : RankStar.Complementary (RankStar.frame (build A)) :=
  (RankStar.frame_iff _).mpr (position (radical A))

theorem frame_order : RankStar.Dominates (RankStar.frame (build A)) (RankStar.frame (build B)) ↔
    RankHom.Order A B := (RankStar.order _ (position (radical A))).trans (build_order A B)

theorem output_order : RankHom.Order (output A) (output B) ↔ RankHom.Order A B := by
  rw [output,output,Three.order]
  exact (RankStar.square_iff _ (position (radical A))).trans (build_order A B)

end RankTwist
