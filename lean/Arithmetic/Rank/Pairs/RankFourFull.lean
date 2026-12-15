import Arithmetic.Rank.Pairs.RankFourOrbit

/-!
Every complementary test of smaller dimension has full row rank at
a simple source. This includes probes in arbitrary coordinates.
-/
noncomputable section
namespace RankFour
open Matrix Module
open scoped Matrix

variable {D Y K : Type} [Field K] [Fintype D] [DecidableEq D]
  [Fintype Y] [DecidableEq Y] {T : Arrangement Y K}

theorem joint (h : Complementary T) {i j : Fin 4} (hne : i ≠ j)
    {x : Y ⊕ Y → K} (hi : (T i)ᵀ *ᵥ x = 0) (hj : (T j)ᵀ *ᵥ x = 0) : x = 0 := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr ((isUnit_transpose _).mpr (h i j hne))
  rw [transpose_fromCols,fromRows_mulVec,hi,hj,mulVec_zero]
  funext y; cases y <;> rfl

omit [DecidableEq D] [DecidableEq Y] in
theorem vanished {U : Matrix Y D K} (hr : Fintype.card Y < Fintype.card D) :
    ∃ x : D → K, x ≠ 0 ∧ U *ᵥ x = 0 := by
  by_contra! h
  have hi : Function.Injective U.mulVecLin := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    exact h x hn hx
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_fintype_fun_eq_card,finrank_fintype_fun_eq_card] at hd
  exact hr.not_ge hd

theorem annihilator {M : Matrix D D K} (hm : Simple M)
    (hr : Fintype.card Y < Fintype.card D) (ht : Complementary T)
    (U V : Matrix (Y ⊕ Y) D K) (hu : (T 0)ᵀ * U = 0) (hv : (T 1)ᵀ * V = 0)
    (hd : (T 2)ᵀ * (U+V) = 0) (hg : (T 3)ᵀ * (U + V*M) = 0) :
    U = 0 ∧ V = 0 := by
  have hv' (x : D → K) : (T 1)ᵀ *ᵥ V *ᵥ x = 0 := by rw [mulVec_mulVec,hv,zero_mulVec]
  have hu' (x : D → K) : (T 0)ᵀ *ᵥ U *ᵥ x = 0 := by rw [mulVec_mulVec,hu,zero_mulVec]
  have hd' (x : D → K) : (T 2)ᵀ *ᵥ U *ᵥ x + (T 2)ᵀ *ᵥ V *ᵥ x = 0 := by
    rw [←Matrix.mulVec_add,←Matrix.add_mulVec,mulVec_mulVec,hd,zero_mulVec]
  have first (x : D → K) (hx : V *ᵥ x = 0) : U *ᵥ x = 0 :=
    joint ht (by decide : (0:Fin 4) ≠ 2) (hu' x) (by simpa [hx] using hd' x)
  have step (x : D → K) (hx : V *ᵥ x = 0) : V *ᵥ M *ᵥ x = 0 := by
    apply joint ht (by decide : (1:Fin 4) ≠ 3) (hv' _)
    have h : (T 3)ᵀ *ᵥ (U + V*M) *ᵥ x = 0 := by rw [mulVec_mulVec,hg,zero_mulVec]
    rwa [Matrix.add_mulVec,first x hx,zero_add,←mulVec_mulVec] at h
  obtain ⟨x,hx,hz⟩ := vanished (U := (T 2)ᵀ * V) hr
  have hz' : V *ᵥ x = 0 :=
    joint ht (by decide : (1:Fin 4) ≠ 2) (hv' x) (by rwa [mulVec_mulVec])
  have hv₀ (y : D → K) : V *ᵥ y = 0 :=
    hm (LinearMap.ker V.mulVecLin) step x hz' hx y
  constructor
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [zero_mulVec]
    exact first _ (hv₀ _)
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [zero_mulVec]
    exact hv₀ _

theorem no_map {M : Matrix D D K} (hm : Simple M)
    (hr : Fintype.card Y < Fintype.card D) (ht : Complementary T)
    (Q : Matrix (Y ⊕ Y) (D ⊕ D) K) (h : ∀ i, (T i)ᵀ * (Q * frame M i) = 0) :
    Q = 0 := by
  let U := Q.submatrix id Sum.inl
  let V := Q.submatrix id Sum.inr
  have he : Q = fromCols U V := by ext i (j|j) <;> rfl
  rw [he] at h ⊢
  obtain ⟨hu,hv⟩ := annihilator hm hr ht U V
    (by simpa [frame,fromCols_mul_fromRows] using h 0)
    (by simpa [frame,fromCols_mul_fromRows] using h 1)
    (by simpa [frame,fromCols_mul_fromRows] using h 2)
    (by simpa [frame,fromCols_mul_fromRows] using h 3)
  rw [hu,hv]
  ext i (j|j) <;> rfl

theorem full {M : Matrix D D K} (hm : Simple M)
    (hr : Fintype.card Y < Fintype.card D) (ht : Complementary T) :
    d (frame M) T = 4 * Fintype.card D * Fintype.card Y := by
  let L := RankHom.obstruction (RankStar.bundle (extend (frame M))) (extend T)
  have hk : LinearMap.ker L = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro Q h
    have hb := (RankStar.blocks (extend (frame M)) (extend T) Q).mp h
    apply no_map hm hr ht Q
    intro i
    simpa [extend] using hb i.castSucc
  have hf := L.finrank_range_add_finrank_ker
  rw [hk,finrank_bot,add_zero] at hf
  rw [←duplicate,RankStar.d,←RankHom.obstruction_rank,hf]
  simp [Module.finrank_matrix]
  ring

end RankFour
