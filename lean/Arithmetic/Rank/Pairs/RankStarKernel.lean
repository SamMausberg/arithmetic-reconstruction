import Arithmetic.Rank.Pairs.RankStarForward

/-!
A graph probe turns the tensor defect into the dimension of an
intertwiner space. All five blocks share one and the same map.
-/
noncomputable section
namespace RankStar
open Matrix Module RankLoop
open scoped Matrix
variable {D Y K : Type} [Field K] [Fintype D] [Fintype Y]
  [DecidableEq D] [DecidableEq Y] (M : Pair D K) (X : Pair Y K)

omit [DecidableEq D] [DecidableEq Y] in
theorem blocks (A : Arrangement D K) (B : Arrangement Y K)
    (Q : Matrix (Y ⊕ Y) (D ⊕ D) K) : Q ∈ LinearMap.ker (RankHom.obstruction (bundle A) B)
      ↔ ∀ i, (B i)ᵀ * (Q * A i) = 0 := by
  have he (i : Fin 5) (u : D) (y : Y) :
      RankHom.obstruction (bundle A) B Q ((i,u),y) = ((B i)ᵀ * (Q * A i)) y u := by
    rw [RankHom.obstruction_apply,RankHom.tested_apply]
    simp [Matrix.mul_apply,bundle]
  rw [LinearMap.mem_ker]
  constructor
  · intro h i
    ext y u
    rw [←he,h]
    rfl
  · intro h
    funext ⟨⟨i,u⟩,y⟩
    rw [he,h]
    rfl

def kernel := LinearMap.ker (RankHom.obstruction (bundle (frame M)) (probes X))

theorem graph_iff (P Q R S : Matrix Y D K) :
    fromBlocks P Q R S ∈ kernel M X ↔ Q = 0 ∧ R = 0 ∧ S = P ∧ P ∈ Hom M X := by
  rw [kernel,blocks]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp [frame,probes,transpose_fromRows,fromBlocks_mul_fromRows,fromCols_mul_fromRows]
      at h₀ h₁
    subst Q R
    simp [frame,probes,transpose_fromRows,fromBlocks_mul_fromRows,fromCols_mul_fromRows,
      neg_add_eq_zero] at h₂
    subst S
    refine ⟨rfl,rfl,rfl,?_⟩
    intro i
    fin_cases i
    · symm
      simpa [frame,probes,transpose_fromRows,fromBlocks_mul_fromRows,fromCols_mul_fromRows,
        neg_add_eq_zero] using h 3
    · symm
      simpa [frame,probes,transpose_fromRows,fromBlocks_mul_fromRows,fromCols_mul_fromRows,
        neg_add_eq_zero] using h 4
  · rintro ⟨rfl,rfl,rfl,h⟩ i
    fin_cases i <;>
      simp [frame,probes,transpose_fromRows,fromBlocks_mul_fromRows,fromCols_mul_fromRows,h 0,h 1]

def kernelEquiv : Hom M X ≃ₗ[K] kernel M X where
  toFun p := ⟨fromBlocks p.val 0 0 p.val,(graph_iff _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl,p.property⟩⟩
  invFun p := ⟨p.val.toBlocks₁₁,by
    have h := p.property
    rw [←fromBlocks_toBlocks p.val,graph_iff] at h
    exact h.2.2.2⟩
  left_inv _ := rfl
  right_inv p := by
    have h := p.property
    rw [←fromBlocks_toBlocks p.val,graph_iff] at h
    apply Subtype.ext
    change fromBlocks p.val.toBlocks₁₁ 0 0 p.val.toBlocks₁₁ = p.val
    simpa only [h.1,h.2.1,h.2.2.1] using fromBlocks_toBlocks p.val
  map_add' p q := by
    apply Subtype.ext
    ext (i|i) (j|j) <;> simp [fromBlocks]
  map_smul' a p := by
    apply Subtype.ext
    ext (i|i) (j|j) <;> simp [fromBlocks]

theorem defect :
    d (frame M) (probes X) + finrank K (Hom M X) = 4 * Fintype.card D * Fintype.card Y := by
  have h := (RankHom.obstruction (bundle (frame M)) (probes X)).finrank_range_add_finrank_ker
  rw [RankHom.obstruction_rank] at h
  rw [d,(kernelEquiv M X).finrank_eq,kernel,h]
  simp [Module.finrank_matrix]
  ring

end RankStar
