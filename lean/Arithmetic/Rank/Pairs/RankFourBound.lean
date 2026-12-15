import Arithmetic.Rank.Pairs.RankFourSplit

/-!
A counterexample to the order of single operators always exists in
dimension bounded by that of the left source. Invertibility of either
of the two required differences is preserved in constructing the test.
-/
noncomputable section
namespace RankFour
open Matrix RankLoop RankLoop.Laws Module Polynomial
open scoped Matrix

variable {D Y K : Type} [Field K] [Fintype D] [Fintype Y]

theorem intertwines (A : Matrix D D K) (T : Matrix Y Y K) (P : Matrix Y D K)
    (h : P*A = T*P) (p : K[X]) (x : D → K) :
    P.mulVecLin ((aeval A.mulVecLin p) x) = (aeval T.mulVecLin p) (P.mulVecLin x) := by
  let G := (AEval'.of T.mulVecLin).toLinearMap.comp P.mulVecLin
  have hx (v : D → K) : G (A.mulVecLin • v) = (X : K[X]) • G v := by
    change AEval'.of T.mulVecLin (P *ᵥ A *ᵥ v) =
      (X : K[X]) • AEval'.of T.mulVecLin (P *ᵥ v)
    rw [AEval'.X_smul_of,Matrix.mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,h]
  let g := LinearMap.ofAEval A.mulVecLin G hx
  exact g.map_smul p (AEval'.of A.mulVecLin x)

variable [DecidableEq D]
  (A : Matrix D D K) (X₀ : Pair Y K)

theorem annihilated {n : ℕ} (c : Cut (pair A) X₀ n)
    (hJ : ∀ x, c.J *ᵥ x ∈ span (pair A) X₀) :
    aeval (c.W 0).mulVecLin A.mulVecLin.charpoly = 0 := by
  let p := A.mulVecLin.charpoly
  have hs : span (pair A) X₀ ≤ LinearMap.ker (aeval (X₀ 0).mulVecLin p) := by
    apply iSup_le
    intro F y hy
    obtain ⟨z,rfl⟩ := hy
    rw [LinearMap.mem_ker,←intertwines A _ _ (F.property 0),show aeval A.mulVecLin p = 0 from
      A.mulVecLin.aeval_self_charpoly,LinearMap.zero_apply,map_zero]
  apply LinearMap.ext
  intro x
  have hz := (intertwines _ _ _ (c.map 0) p x).trans
    (LinearMap.mem_ker.mp (hs (hJ x)))
  simpa only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,c.left,Matrix.one_mulVec,
    Matrix.mulVec_zero,LinearMap.zero_apply] using congrArg (fun y => c.C *ᵥ y) hz

theorem identical {n : ℕ} (c : Cut (pair A) X₀ n) : c.W = pair (c.W 0) := by
  let q : NCPoly.Expr (Fin 2) := NCPoly.Expr.var 1 - NCPoly.Expr.var 0
  have h : Satisfies {q} (pair A) := by simp [Satisfies,q,pair]
  have hh := c.closed _ h q (Set.mem_singleton _)
  rw [show q = NCPoly.Expr.var 1 - NCPoly.Expr.var 0 from rfl,NCPoly.eval_sub,sub_eq_zero] at hh
  funext i
  fin_cases i
  · rfl
  · exact hh

def Position (A : Matrix D D K) := IsUnit A ∧ IsUnit (A-1)

omit [DecidableEq D] in
def Bounded (B : Matrix D D K) := ∀ (k : ℕ), k ≤ Fintype.card D →
  ∀ T : Matrix (Fin k) (Fin k) K, Position T →
    finrank K (Hom (pair A) (pair T)) ≤ finrank K (Hom (pair B) (pair T))

variable {A}
theorem bound (B : Matrix D D K) (h : Position A) :
    Bounded A B ↔ RankLoop.Order (pair A) (pair B) := by
  constructor
  · intro hd r X₀
    obtain ⟨n,c,hJ⟩ := RankStar.precise (pair A) X₀
    have hx : IsUnit (c.W 0) :=
      RankStar.preserve _ _ c hJ (NCPoly.Expr.var 0) h.1
    have hy := RankStar.preserve _ _ c hJ (NCPoly.Expr.var 0 - 1) (by simpa [pair] using h.2)
    rw [NCPoly.eval_sub,NCPoly.eval_one,NCPoly.eval_var] at hy
    have hn := split _ _ A.mulVecLin.charpoly_monic.ne_zero (annihilated A X₀ c hJ)
    rw [LinearMap.charpoly_natDegree,Module.finrank_fintype_fun_eq_card] at hn
    obtain ⟨s⟩ := hn
    calc
      finrank K (Hom (pair A) X₀) ≤ finrank K (Hom (pair A) c.W) :=
        LinearMap.finrank_le_finrank_of_injective c.restrict_inj
      _ ≤ finrank K (Hom (pair B) c.W) := by
        rw [identical _ _ c,s.dimension A,s.dimension B]
        exact Finset.sum_le_sum fun i _ =>
          hd _ (s.small i) _ ⟨s.invertible hx i,s.shifted hy i⟩
      _ ≤ finrank K (Hom (pair B) X₀) :=
        LinearMap.finrank_le_finrank_of_injective (c.include_inj (pair B))
  · exact fun h' k _ T _ => h' k (pair T)

end RankFour
