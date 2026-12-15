import Arithmetic.Rank.Pairs.RankStarPosition

/-!
The pairwise complementary restriction on the probes costs nothing
when the first input is a complementary frame. On the sum of the images
of all intertwiners, every invertible source polynomial is still invertible.
-/
noncomputable section
namespace RankStar
open Matrix Module LinearMap RankLoop RankLoop.Laws NCPoly
open scoped Matrix
variable {D Y K : Type} [Field K] [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
  (A : Pair D K) (X : Pair Y K)
theorem precise : ∃ n, ∃ c : Cut A X n, ∀ x, c.J *ᵥ x ∈ span A X := by
  obtain ⟨n,J,C,hL,hJ,hC⟩ := RankMod.coordinates (span A X)
  let W (i : Fin 2) := C * (X i * J)
  have ht (i : Fin 2) : J * W i = X i * J := by
    rw [show W i = C * (X i * J) from rfl,←Matrix.mul_assoc]
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec _ (X i) J]
    exact hC _ (invariant A X i _ (hJ _))
  refine ⟨n,⟨J,C,W,hL,?_,ht,?_⟩,hJ⟩
  · intro F
    rw [←Matrix.mul_assoc]
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [←Matrix.mulVec_mulVec]
    exact hC _ (inside A X F ⟨_,rfl⟩)
  · intro R hR p hp
    have he : eval X p * J = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [←Matrix.mulVec_mulVec,Matrix.zero_mulVec]
      exact mem_ker.mp (vanishes A X (hR p hp) (hJ _))
    rw [← Matrix.one_mul (eval W p),←hL,Matrix.mul_assoc,intertwines ht p,he,Matrix.mul_zero]

theorem preserve {n : ℕ} (c : Cut A X n) (hJ : ∀ x, c.J *ᵥ x ∈ span A X)
    (p : Expr (Fin 2)) (hp : IsUnit (eval A p)) : IsUnit (eval c.W p) := by
  have hs : span A X ≤ range (c.J * eval c.W p).mulVecLin := by
    apply iSup_le
    intro F y hy
    obtain ⟨z,rfl⟩ := hy
    obtain ⟨w,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hp z
    refine ⟨(c.C * F.val) *ᵥ w,?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec,intertwines c.map p,Matrix.mul_assoc,c.fix,intertwines F.property p]
  rw [←Matrix.mulVec_surjective_iff_isUnit]
  intro x
  obtain ⟨y,hy⟩ := hs (hJ x)
  use y
  rw [Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec] at hy
  simpa only [Matrix.mulVec_mulVec,← Matrix.mul_assoc,c.left,Matrix.one_mul,Matrix.one_mulVec] using
    congrArg (fun z => c.C *ᵥ z) hy

theorem protected_cut (h : Position A) :
    ∃ n, ∃ c : Cut A X n, Position c.W := by
  obtain ⟨n,c,hJ⟩ := precise A X
  refine ⟨n,c,?_,?_,?_,?_,?_⟩
  · exact preserve _ _ c hJ (Expr.var 0) h.1
  · exact preserve _ _ c hJ (Expr.var 1) h.2.1
  · have hh := preserve A X c hJ (Expr.var 0 - 1) (by simpa using h.2.2.1)
    rw [NCPoly.eval_sub,NCPoly.eval_one] at hh
    exact hh
  · have hh := preserve A X c hJ (Expr.var 1 - 1) (by simpa using h.2.2.2.1)
    rw [NCPoly.eval_sub,NCPoly.eval_one] at hh
    exact hh
  · have hh := preserve A X c hJ (Expr.var 1 - Expr.var 0) (by simpa using h.2.2.2.2)
    rw [NCPoly.eval_sub,NCPoly.eval_var] at hh
    exact hh

variable {A} (B : Pair D K)
theorem order (h : Position A) :
    Dominates (frame A) (frame B) ↔ RankLoop.Order A B := by
  constructor
  · intro hd r Y
    obtain ⟨n,c,hc⟩ := protected_cut A Y h
    have hl := hd _ (probes c.W) ((probes_iff _).mpr hc)
    have ha := defect A c.W
    have hb := defect B c.W
    calc
      finrank K (Hom A Y) ≤ finrank K (Hom A c.W) :=
        LinearMap.finrank_le_finrank_of_injective c.restrict_inj
      _ ≤ finrank K (Hom B c.W) := by omega
      _ ≤ finrank K (Hom B Y) :=
        LinearMap.finrank_le_finrank_of_injective (c.include_inj B)
  · exact fun ho => dominates (frame_order ho)

theorem square_iff (h : Position A) :
    RankHom.Order (square A) (square B) ↔ RankLoop.Order A B :=
  ⟨fun ho => (order B h).mp (dominates ho),frame_order⟩

end RankStar
