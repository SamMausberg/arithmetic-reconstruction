import Arithmetic.Arrangements.Orbits.CommuteTarget

/-! The solution spaces of the target equations are adjoint to the
two commuting operators. The three quadratic words give reflection. -/
noncomputable section
namespace Orbit.Radical
open RankLoop RankLinear
variable {U V Y Z K : Type} [Field K] [Fintype U] [Fintype V] [DecidableEq U]
 [Fintype Y] [Fintype Z]
 (A : Fin 3 → Matrix V U K) (X : Pair Y K)

omit [DecidableEq U] [Fintype U] in
theorem coeff_test (p : Test A (probe X)) (u : U) :
    weight A (fun v => (p.val.2 v).val) u = (p.val.1 u).val.2 := by
  funext i
  have h := congrArg (nodes X).subtype (p.property i u)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

def toPair (p : Test A (probe X)) : Hom (encode A) X := by
  let L : Matrix Y (Layer U V) K := Matrix.of fun y =>
    Sum.elim (fun a => (p.val.1 a.2).val.1 a.1 y) (fun v => (p.val.2 v).val y)
  refine ⟨L,(intertwine X A L).mpr ⟨fun u => ?_,fun v => (p.val.2 v).property⟩⟩
  change Valid X (p.val.1 u).val.1 (weight A (fun v => (p.val.2 v).val) u)
  rw [coeff_test]
  exact (p.val.1 u).property.1

def fromPair (M : Hom (encode A) X) : Test A (probe X) := by
  obtain h := (intertwine X A M.val).mp M.property
  let q : V → nodes X := fun v => ⟨_,h.2 v⟩
  let p : U → sources X := fun u => ⟨(cols M.val u,weight A (rows M.val) u),
    h.1 u,fun i => (nodes X).sum_mem fun v _ => (nodes X).smul_mem _ (h.2 v)⟩
  refine ⟨(p,q),fun i u => ?_⟩
  change ∑ v, A i v u • q v = probe X i (p u)
  apply (nodes X).injective_subtype
  rw [map_sum]
  simp only [map_smul]
  rfl

def homEquiv : Test A (probe X) ≃ₗ[K] Hom (encode A) X where
  toFun := toPair A X
  map_add' p q := by apply Subtype.ext; ext y (⟨j,u⟩|v) <;> rfl
  map_smul' a p := by apply Subtype.ext; ext y (⟨j,u⟩|v) <;> rfl
  invFun := fromPair A X
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    funext u
    exact Subtype.ext (Prod.ext rfl (coeff_test A X p u))
  right_inv M := by apply Subtype.ext; ext y (⟨j,u⟩|v) <;> rfl

theorem forward {A B : Fin 3 → Matrix V U K} (h : RankHom.Order A B) :
    Order (encode A) (encode B) := by
  intro n X
  rw [← (homEquiv A X).finrank_eq,← (homEquiv B X).finrank_eq]
  exact test_order (probe X) h

def word (i : Fin 3) : Words.Word := [low i,high i]

theorem recovered [DecidableEq V] (T : Fin 3 → Matrix Y Z K) :
    (RankHom.pencil (Words.value (encode A) ∘ word) T).rank =
      (RankHom.pencil A T).rank := by
  let s : Layer U V × Y → Option (V × Y) := fun p =>
    p.1.getRight?.map fun v => (v,p.2)
  let t : Layer U V × Z → Option (U × Z) := fun p =>
    match p.1 with
    | .inl (j,u) => if j = 0 then some (u,p.2) else none
    | .inr _ => none
  have hw : Words.value (encode A) ∘ word = pull (encode A) := by
    funext i; simp [Words.value,word,pull]
  have he : RankHom.pencil (Words.value (encode A) ∘ word) T =
      cut (RankHom.pencil A T) s t := by
    rw [hw]
    ext ⟨⟨i,u⟩|v,y⟩ ⟨⟨j,a⟩|b,z⟩ <;>
      simp [RankHom.pencil,recover,corner,cut,s,t]
    all_goals by_cases h : j = 0 <;> simp [h]
  rw [he]
  exact cut_exact _ _ _ (fun p => (.inr p.1,p.2)) (fun p => (.inl (0,p.1),p.2))
    (fun _ => rfl) (fun _ => by simp [t])

theorem order [DecidableEq V] (B : Fin 3 → Matrix V U K) :
    Order (encode A) (encode B) ↔ RankHom.Order A B := by
  refine ⟨fun h => (RankHom.order_iff _ _).mpr ?_,forward⟩
  intro Y Z _ _ T
  rw [← recovered B,← recovered A]
  exact Words.monotone h _ word Y Z T

end Orbit.Radical
