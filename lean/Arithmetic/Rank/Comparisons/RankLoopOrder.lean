import Arithmetic.Rank.Comparisons.RankLoopDiagonal

/-!
Reflection as well as preservation of Hom order. Encoding each
Kronecker representation as a pair of square matrices increases the
total dimension by a factor of five.
-/
namespace RankLoop
noncomputable section
open Module
variable {K : Type*} [Field K] {D E R S : Type} [Fintype D] [Fintype E]
  [Fintype R] [Fintype S]

def relabel (e : D ≃ E) (A : Pair D K) : Pair E K :=
  fun i => Matrix.reindex e e (A i)

theorem relabel_iff (e : D ≃ E) (f : R ≃ S) (A : Pair D K) (X : Pair R K)
    (p : Matrix R D K) :
    (Matrix.reindex f e p) ∈ Hom (relabel e A) (relabel f X) ↔ p ∈ Hom A X := by
  have mul {U V W U' V' W' : Type} [Fintype V] [Fintype V']
      (u : U ≃ U') (v : V ≃ V') (w : W ≃ W') (M : Matrix U V K) (N : Matrix V W K) :
      Matrix.reindex u v M * Matrix.reindex v w N = Matrix.reindex u w (M*N) := by
    ext i j
    exact v.symm.sum_comp fun k => M (u.symm i) k * N k (w.symm j)
  simp only [mem_hom,relabel,mul,(Matrix.reindex f e).injective.eq_iff]

def relabelEquiv (e : D ≃ E) (f : R ≃ S) (A : Pair D K) (X : Pair R K) :
    Hom A X ≃ₗ[K] Hom (relabel e A) (relabel f X) where
  toFun p := ⟨_,(relabel_iff e f A X p.val).mpr p.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨(Matrix.reindex f e).symm p.val,(relabel_iff e f A X _).mp
    (by rw [Equiv.apply_symm_apply]; exact p.property)⟩
  left_inv p := Subtype.ext ((Matrix.reindex f e).symm_apply_apply p.val)
  right_inv p := Subtype.ext ((Matrix.reindex f e).apply_symm_apply p.val)

theorem general {A B : Pair D K} (h : Order A B) (X : Pair R K) :
    finrank K (Hom A X) ≤ finrank K (Hom B X) := by
  let e := Fintype.equivFin R
  rw [(relabelEquiv (Equiv.refl D) e A X).finrank_eq,
      (relabelEquiv (Equiv.refl D) e B X).finrank_eq]
  exact h _ _

theorem relabel_order (e : D ≃ E) (A B : Pair D K) :
    Order (relabel e A) (relabel e B) ↔ Order A B := by
  constructor
  · intro h r X
    rw [(relabelEquiv e (Equiv.refl _) A X).finrank_eq,
        (relabelEquiv e (Equiv.refl _) B X).finrank_eq]
    exact h _ _
  · intro h r X
    have ha := (relabelEquiv e (Equiv.refl _) A X).finrank_eq
    have hb := (relabelEquiv e (Equiv.refl _) B X).finrank_eq
    exact ha ▸ hb ▸ h r X

theorem order [DecidableEq D] [DecidableEq E] (A B : Fin 3 → Matrix E D K) :
    Order (embed A) (embed B) ↔ RankHom.Order A B := by
  refine ⟨?_,forward⟩
  intro h r s X
  rw [← (fullyFaithful A X).finrank_eq,← (fullyFaithful B X).finrank_eq]
  exact general h _

end
end RankLoop
