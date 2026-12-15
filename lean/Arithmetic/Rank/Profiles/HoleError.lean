import Arithmetic.Rank.Profiles.HoleEntries

/-! Extract the three errors from private rows and set every hole at equality. -/
noncomputable section
namespace IndependentHoles
open Module LinearMap NCPoly RankGap.Transfer

variable {K R C G E : Type} [Field K] [AddCommGroup E] [Module K E]
  [Fintype C] [Fintype G] [DecidableEq C]

def readA (i : R) (j : C) : PrivateRows R C E →ₗ[K] E where
  toFun y := y.1 i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def readB (i : R) (j : C) : PrivateRows R C E →ₗ[K] E where
  toFun y := y.2 i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def output (j : C) : E →ₗ[K] Columns C E :=
  (LinearMap.inl K _ _).comp (LinearMap.single K (fun _ => E) j)

theorem output_error (L : Pencil K R C G) (q : Blanks K R C G E) (i : R) (j : C) :
    (readA i j).comp ((S L q).comp (output j)) = q.u i j - q.z i j := by
  apply LinearMap.ext
  intro x
  let v : C → E := Pi.single j x
  change (S L q (v,0)).1 i j = q.u i j x - q.z i j x
  rw [first]
  have h (k : C) : (if k = j then (0 : End K E) else q.off i j k) (v k) = 0 := by
    by_cases h : k = j <;> simp [h,v]
  have hz : ∑ k, q.z i k (v k) = q.z i j x := by
    rw [Finset.sum_eq_single j]
    · simp [v]
    · intro k _ hk
      simp [v,hk]
    · simp
  have hv : ∑ k, v k = x := by simp [v,Pi.single_apply]
  dsimp only
  simp only [h,Finset.sum_const_zero,hz,hv,map_zero,add_zero]
  abel

theorem extra_error (L : Pencil K R C G) (q : Blanks K R C G E) (i : R) (j : C) :
    (readA i j).comp ((S L q).comp (LinearMap.inr K _ _)) = q.u i j - q.y i j := by
  apply LinearMap.ext
  intro x
  change (S L q (0,x)).1 i j = q.u i j x - q.y i j x
  rw [first]
  simp only [Pi.zero_apply,map_zero,Finset.sum_const_zero,zero_add]
  abel

theorem value_error (L : Pencil K R C G) (q : Blanks K R C G E) (i : R) (j : C) :
    (readB i j).comp ((S L q).comp (LinearMap.inr K _ _)) = affine L q.x i j - q.y i j := by
  apply LinearMap.ext
  intro x
  change (S L q (0,x)).2 i j = _
  rw [second]
  simp only [Pi.zero_apply,map_zero,Finset.sum_const_zero,zero_add]

def fill (L : Pencil K R C G) (x : G → End K E) : Blanks K R C G E where
  z := affine L x
  y := affine L x
  x := x
  u := affine L x
  off i j k := affine L x i k - affine L x i j
  row _ _ _ := 0

theorem fill_zero (L : Pencil K R C G) (x : G → End K E) : S L (fill L x) = 0 := by
  apply LinearMap.ext
  intro v
  apply Prod.ext <;> funext i j
  · rw [first]
    have hoff (k : C) : (if k = j then (0 : End K E) else (fill L x).off i j k) =
        affine L x i k - affine L x i j := by
      by_cases he : k = j
      · simp [he]
      · rw [if_neg he]
        rfl
    simp only [hoff]
    simp only [sub_apply,Finset.sum_sub_distrib,fill,map_add,map_sum,
      zero_apply,Prod.fst_zero,Pi.zero_apply]
    abel
  · rw [second]
    simp [fill]

variable [FiniteDimensional K E] [Fintype R]

theorem error_bound (L : Pencil K R C G) (q : Blanks K R C G E) (i : R) (j : C) :
    rk (affine L q.x i j - q.z i j) ≤ 3 * rk (S L q) := by
  have corner (a : PrivateRows R C E →ₗ[K] E) (b : E →ₗ[K] Columns C E) :
      rk (a.comp ((S L q).comp b)) ≤ rk (S L q) :=
    (rk_comp_right _ _).trans (rk_comp_left _ _)
  have e1 := corner (readA i j) (output j)
  have e2 := corner (readA i j) (LinearMap.inr K _ _)
  have e3 := corner (readB i j) (LinearMap.inr K _ _)
  rw [output_error] at e1
  rw [extra_error,rk_symm] at e2
  rw [value_error] at e3
  have h1 := rk_triangle (affine L q.x i j) (q.y i j) (q.z i j)
  have h2 := rk_triangle (q.y i j) (q.u i j) (q.z i j)
  omega

omit [Fintype G] [DecidableEq C] [Fintype R] [FiniteDimensional K E] in
theorem Z_rank (q : Blanks K R C G E) : rk (Z q) = rk (blockOp q.z) := by
  have onto : Function.Surjective (LinearMap.fst K (C → E) E) :=
    fun v => ⟨(v,0),rfl⟩
  rw [Z,rk,rk,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr onto)]

theorem copy_bound (L : Pencil K R C G) (q : Blanks K R C G E) :
    rk (now L q.x) ≤ rk (Z q) + 3 * Fintype.card R * Fintype.card C * rk (S L q) := by
  rw [Z_rank]
  apply (rk_le _ _).trans
  apply Nat.add_le_add_left
  apply (block_rank_le _).trans
  calc
    _ ≤ ∑ _i : R, ∑ _j : C, 3 * rk (S L q) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [block_sub,now,block_blockOp,block_blockOp]
      exact error_bound L q i j
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Finset.sum_const,Finset.card_univ,
        smul_eq_mul,smul_eq_mul]
      ring

end IndependentHoles
