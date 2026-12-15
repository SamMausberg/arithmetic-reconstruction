import Arithmetic.Arrangements.Orbits.OrbitPolynomial

/-! The affine pencils, polynomial probes and all Hom inequalities agree. -/
noncomputable section
namespace Orbit.Words
open RankLoop
variable {K : Type} [Field K] {D E : Type} [Fintype D] [Fintype E]
  [DecidableEq D] [DecidableEq E]

def linearWord : Option (Fin 2) → Word
  | none => []
  | some i => [i]

def affine (A : Pair D K) := value A ∘ linearWord

theorem affine_iff (A : Pair D K) (X : Pair E K) (p : Matrix E D K × Matrix E D K) :
    p ∈ RankHom.Hom (affine A) (affine X) ↔ p.2 = p.1 ∧ p.1 ∈ RankLoop.Hom A X := by
  simp only [RankHom.mem_hom,RankLoop.mem_hom]
  have ha (Y : Pair D K) (i : Fin 2) : affine Y (some i) = Y i := by simp [affine,value,linearWord]
  have hx (Y : Pair E K) (i : Fin 2) : affine Y (some i) = Y i := by simp [affine,value,linearWord]
  constructor
  · intro h
    have hp : p.2 = p.1 := by simpa [affine,linearWord] using h none
    exact ⟨hp,fun i => by simpa only [ha,hx,hp] using h (some i)⟩
  · rintro ⟨he,h⟩ (_|i)
    · simp [affine,linearWord,he]
    · rw [ha,hx,he,h]

def affineEquiv (A : Pair D K) (X : Pair E K) :
    RankLoop.Hom A X ≃ₗ[K] RankHom.Hom (affine A) (affine X) where
  toFun p := ⟨(p.val,p.val),(affine_iff _ _ _).mpr ⟨rfl,p.property⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨p.val.1,((affine_iff _ _ _).mp p.property).2⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl ((affine_iff _ _ _).mp p.property).1.symm)

theorem equivalence (A B : Pair D K) :
    RankLoop.Order A B ↔ RankHom.Pencils (affine A) (affine B) := by
  constructor
  · exact fun h => monotone h _ linearWord
  · intro h n X
    rw [(affineEquiv A X).finrank_eq,(affineEquiv B X).finrank_eq]
    exact (RankHom.order_iff _ _).mpr h _ _ _

theorem tests_iff (A B : Pair D K) : Tests A B ↔ RankLoop.Order A B :=
  ⟨fun h => (equivalence _ _).mpr (h _ linearWord),monotone⟩

end Orbit.Words
