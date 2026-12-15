import Arithmetic.Rank.Comparisons.RankModOrder
import Arithmetic.Rank.Profiles.NCPoly

/-!
Hom order of a module satisfying any set of relations only needs probes
satisfying those same relations. The second module need not satisfy them.
-/
namespace RankLoop.Laws
open NCPoly LinearMap Module
open scoped Matrix
variable {K : Type*} [Field K] {D Y : Type} [Fintype D] [Fintype Y]
  [DecidableEq D] [DecidableEq Y]

abbrev Theory := Set (Expr (Fin 2))

def Satisfies (R : Theory) (A : Pair D K) := ∀ p ∈ R, eval A p = 0

def Relative (R : Theory) (A B : Pair D K) :=
  ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (X : Pair Y K), Satisfies R X →
    finrank K (Hom A X) ≤ finrank K (Hom B X)

theorem intertwines {A : Pair D K} {X : Pair Y K} {F : Matrix Y D K}
    (h : ∀ i, F * A i = X i * F) (p : Expr (Fin 2)) :
    F * eval A p = eval X p * F := by
  induction p with
  | var i => exact h _
  | nat n =>
    simp only [eval]
    induction n with
    | zero => simp
    | succ n ih => simp [Nat.cast_succ,Matrix.mul_add,Matrix.add_mul,ih]
  | neg p ih => simp [eval,Matrix.mul_neg,Matrix.neg_mul,ih]
  | add p q ih jh => simp [eval,Matrix.mul_add,Matrix.add_mul,ih,jh]
  | mul p q ih jh =>
    rw [eval,eval,←Matrix.mul_assoc,ih,Matrix.mul_assoc,jh,Matrix.mul_assoc]

noncomputable def span (A : Pair D K) (X : Pair Y K) : Submodule K (Y → K) :=
  ⨆ F : Hom A X, range F.val.mulVecLin

variable (A : Pair D K) (X : Pair Y K)

omit [DecidableEq D] [DecidableEq Y] in
theorem inside (F : Hom A X) : range F.val.mulVecLin ≤ span A X :=
  le_iSup (fun G : Hom A X => range G.val.mulVecLin) F

omit [DecidableEq D] [DecidableEq Y] in
theorem invariant (i : Fin 2) : ∀ y ∈ span A X, X i *ᵥ y ∈ span A X := by
  have hs : span A X ≤ (span A X).comap (X i).mulVecLin := by
    apply iSup_le
    intro F y hF
    obtain ⟨z,rfl⟩ := hF
    change X i *ᵥ F.val *ᵥ z ∈ span A X
    rw [Matrix.mulVec_mulVec,←F.property i,←Matrix.mulVec_mulVec]
    exact inside A X F ⟨_,rfl⟩
  exact fun _ hy => hs hy

theorem vanishes {p : Expr (Fin 2)} (hp : eval A p = 0) :
    span A X ≤ ker (eval X p).mulVecLin := by
  apply iSup_le
  intro F y hF
  obtain ⟨z,rfl⟩ := hF
  rw [mem_ker,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,
    ←intertwines F.property p,hp,Matrix.mul_zero,Matrix.zero_mulVec]

structure Cut (n : ℕ) where
  J : Matrix Y (Fin n) K
  C : Matrix (Fin n) Y K
  W : Pair (Fin n) K
  left : C * J = 1
  fix : ∀ F : Hom A X, J * (C * F.val) = F.val
  map : ∀ i, J * W i = X i * J
  closed : ∀ R, Satisfies R A → Satisfies R W

theorem cut : ∃ n, Nonempty (Cut A X n) := by
  obtain ⟨n,J,C,hL,hJ,hC⟩ := RankMod.coordinates (span A X)
  let W (i : Fin 2) := C * (X i * J)
  have ht (i : Fin 2) : J * W i = X i * J := by
    rw [show W i = C * (X i * J) from rfl,←Matrix.mul_assoc]
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec _ (X i) J]
    exact hC _ (invariant A X i _ (hJ _))
  refine ⟨n,⟨J,C,W,hL,?_,ht,?_⟩⟩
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

end RankLoop.Laws
