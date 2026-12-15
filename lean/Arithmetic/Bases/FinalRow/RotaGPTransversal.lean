import Arithmetic.Bases.FinalRow.RotaGPCube

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-! From degenerate opposite pairs to a common transversal line. -/

private def deltaQ (q : Row → Vec K) : Vec K →ₗ[K] (Fin 3 → K) where
  toFun z i := (q i.succ - q 0) ⬝ᵥ z
  map_add' x y := funext fun _ ↦ dotProduct_add _ x y
  map_smul' c x := funext fun _ ↦ dotProduct_smul c _ x

private lemma delta_rank {q a : Row → Vec K}
    (h : ∀ i j, q i ⬝ᵥ a j = if i = j then 1 else 0) :
    finrank K (LinearMap.ker (deltaQ q)) = 2 := by
  have hs : Function.Surjective (deltaQ q) := by
    intro u
    refine ⟨∑ j : Fin 3, u j • a j.succ, ?_⟩
    ext i
    change (q i.succ - q 0) ⬝ᵥ _ = u i
    simp [dotProduct_sum,dotProduct_smul,sub_dotProduct,h,Ne.symm (Fin.succ_ne_zero _)]
  have hr := LinearMap.finrank_range_add_finrank_ker (deltaQ q)
  rw [LinearMap.range_eq_top.2 hs, finrank_top] at hr
  have hh : 3 + finrank K (LinearMap.ker (deltaQ q)) = 5 := by
    simpa [Vec, Idx] using hr
  omega

lemma pairFlat_mem (m : Row → Bool → Vec K) (i : Row) (b : Bool) :
    m i b ∈ pairFlat m i := by
  cases b
  · exact left_span
  · exact right_span

variable {m : Row → Bool → Vec K} {F : Cub → Vec K} {w : Vec K}

lemma common_line (p : Pattern m F) (hw : ∀ i b, w ⬝ᵥ m i b ≠ 0) (s : Cub)
    (hs : ∀ i, w ∈ span K {F (flip s i), F (opp (flip s i))}) : HasLine m := by
  choose c d h using fun i ↦ mem_span_pair.1 (hs i)
  let q (i : Row) := c i • F (flip s i)
  let z (i : Row) (e : Bool) := (w ⬝ᵥ m i e)⁻¹ • m i e
  have hz (i j : Row) (e : Bool) :
      q i ⬝ᵥ z j e = if flip s i j = e then 0 else 1 := by
    unfold z q
    rw [dotProduct_smul]
    split
    next he => rw [smul_dotProduct,p.zero he,smul_zero,smul_zero]
    next he =>
      have he' : opp (flip s i) j = e :=
        (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ he
      have hh := congrArg (fun x : Vec K ↦ x ⬝ᵥ m j e) (h i)
      simp only [add_dotProduct,smul_dotProduct,p.zero he',smul_zero,add_zero] at hh
      rw [smul_dotProduct,hh,smul_eq_mul,inv_mul_cancel₀ (hw j e)]
  have ha (i j : Row) : q i ⬝ᵥ z j (s j) = if i = j then 1 else 0 := by
    by_cases he : i = j <;> simp [hz,flip_at,he]
  have hb (i j : Row) : q i ⬝ᵥ (z j false + z j true) = 1 := by
    rw [dotProduct_add,hz,hz]
    cases flip s i j <;> simp
  refine ⟨LinearMap.ker (deltaQ q), delta_rank (a:=fun j ↦ z j (s j)) ha, fun j hd ↦ ?_⟩
  let r := z j false + z j true
  have h1 : r ∈ LinearMap.ker (deltaQ q) := by
    rw [LinearMap.mem_ker]
    ext i
    change (q i.succ - q 0) ⬝ᵥ (z j false + z j true) = 0
    rw [sub_dotProduct,hb,hb,sub_self]
  have h2 : r ∈ pairFlat m j :=
    add_mem ((pairFlat m j).smul_mem _ (pairFlat_mem m j _))
      ((pairFlat m j).smul_mem _ (pairFlat_mem m j _))
  have he := Submodule.disjoint_def.1 hd r h1 h2
  have hc : q 0 ⬝ᵥ r = 1 := hb 0 j
  rw [he, dotProduct_zero] at hc
  exact zero_ne_one hc

lemma transversal_of_projection (hg : General m) (p : Pattern m F)
    (hw : ∀ i b, w ⬝ᵥ m i b ≠ 0)
    {π : Vec K →ₗ[K] Quad K} (hπ : LinearMap.ker π = span K {w})
    (W : Submodule K (Six K)) (hW : finrank K W ≤ 2)
    (hv : ∀ s, wedge (π (F s)) (π (F (opp s))) ∈ W) :
    HasLine m := by
  have hn : w ≠ 0 := fun h ↦ hw 0 true (by rw [h, zero_dotProduct])
  obtain ⟨s, hs⟩ := projected_cube hg p hπ hn W hW hv
  exact common_line p hw s hs

end Rota.Field5.GP
