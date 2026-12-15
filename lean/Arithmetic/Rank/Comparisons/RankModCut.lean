import Arithmetic.Rank.Comparisons.RankModSpan
namespace RankMod
open RankLoop Module
open scoped Matrix
variable {K : Type*} [Field K] {D Y : Type} [Fintype D] [Fintype Y]
  [DecidableEq D] [DecidableEq Y]

structure Cut (M : Pair D K) (X : Pair Y K) (n : ℕ) where
  J : Matrix Y (Fin n) K
  C : Matrix (Fin n) Y K
  W : Pair (Fin n) K
  left : C * J = 1
  fix : ∀ F : Hom (encode M) X, J * (C * first F.val) = first F.val
  cube : X 0 ^ 3 * J = J
  negative : X 1 * J = -J
  map : ∀ i, J * W i = unpack X i * J

theorem cut (M : Pair D K) (X : Pair Y K) : ∃ n, Nonempty (Cut M X n) := by
  obtain ⟨n,J,C,hL,hJ,hC⟩ := coordinates (span M X)
  let W (i : Fin 2) := C * (unpack X i * J)
  have agree {A B : Matrix Y Y K}
      (hh : ∀ F : Hom (encode M) X, A * first F.val = B * first F.val) : A*J = B*J := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact span_agree M X hh _ (hJ _)
  refine ⟨n,⟨J,C,W,hL,?_,?_,?_,?_⟩⟩
  · intro F
    rw [←Matrix.mul_assoc]
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [←Matrix.mulVec_mulVec]
    exact hC _ (first_range M X F ⟨_,rfl⟩)
  · have hh := agree (A := X 0 ^ 3) (B := 1) (fun F => by
      rw [Matrix.one_mul]; exact (first_mem M X F).1)
    simpa using hh
  · have hh := agree (A := X 1) (B := -1) (fun F => by
      rw [Matrix.neg_mul,Matrix.one_mul]; exact (first_mem M X F).2.1)
    simpa using hh
  · intro i
    rw [show W i = C * (unpack X i * J) from rfl,←Matrix.mul_assoc]
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [←Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec _ (unpack X i) J]
    exact hC _ (span_invariant M X i _ (hJ _))

namespace Cut
variable {M : Pair D K} {X : Pair Y K} {n : ℕ} (c : Cut M X n)

def restrict : Hom (encode M) X →ₗ[K] Hom M c.W where
  toFun F := ⟨c.C * first F.val,fun i => by
    rw [Matrix.mul_assoc,(first_mem M X F).2.2 i]
    have he : c.C * c.J * (c.W i * (c.C*first F.val)) = c.C * (unpack X i * first F.val) := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc c.J,c.map,Matrix.mul_assoc,c.fix]
    rw [c.left,Matrix.one_mul] at he
    exact he.symm⟩
  map_add' F G := by
    apply Subtype.ext
    exact Matrix.mul_add _ (first F.val) (first G.val)
  map_smul' a F := by
    apply Subtype.ext
    exact Matrix.mul_smul c.C a (first F.val)

theorem restrict_inj : Function.Injective c.restrict := by
  intro F G h
  have he : c.C * first F.val = c.C * first G.val := congrArg Subtype.val h
  have hf := congrArg (fun p => c.J*p) he
  simp only [c.fix] at hf
  exact Subtype.ext <| (extend_first F.property).symm.trans
    ((congrArg (extend X) hf).trans (extend_first G.property))

end Cut
end RankMod
