import Arithmetic.Arrangements.Tensors.TensorSummands
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

/-!
# The last full-support summand is a circuit

For the concluding classification in Theorem 12.8, assume that every
proper sublist is direct. On an indecomposable full-support arrangement
a projection onto a single relation must be injective. This forces all
labels and the relation space to be one-dimensional.
-/

namespace TensorSummands

open LinearMap Module

variable {K I V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [Fintype I]

/-- The direct sum of the labels maps to the ambient space by addition. -/
def total (X : I → Submodule K V) : ((i : I) → X i) →ₗ[K] V :=
  ∑ i, (X i).subtype.comp (LinearMap.proj i)

theorem total_apply (X : I → Submodule K V) (x : (i : I) → X i) :
    total X x = ∑ i, (x i).val := by
  simp only [total, sum_apply, comp_apply, proj_apply, Submodule.subtype_apply]

/-- Every proper sublist is a direct sum. Equivalently a relation
with one zero component is identically zero. -/
def ProperDirect (X : I → Submodule K V) : Prop :=
  ∀ (x : (i : I) → X i), (∑ i, (x i).val) = 0 → ∀ i, x i = 0 → x = 0

variable {X : I → Submodule K V}

theorem total_single [DecidableEq I] (X : I → Submodule K V) (i : I) (x : X i) :
    total X (Pi.single i x) = x.val := by
  rw [total_apply, Finset.sum_eq_single i, Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    rfl
  · simp

theorem Indecomposable.spanning [Nonempty I] (h : Indecomposable X) (hf : Full X) :
    range (total X) = ⊤ := by
  classical
  have hs (i : I) (x : V) (hx : x ∈ X i) : x ∈ range (total X) :=
    ⟨Pi.single i (⟨x,hx⟩ : X i), total_single X i ⟨x,hx⟩⟩
  obtain ⟨T,hT⟩ := (range (total X)).exists_isCompl
  rcases h _ _ hT (fun i x hx =>
    ⟨x, hs i x hx, hx, 0, T.zero_mem, (X i).zero_mem, add_zero x⟩) with hu | ht
  · obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨x,hx,hne⟩ := hf i
    exact (hne (show x ∈ (⊥ : Submodule K V) by rw [← hu]; exact hs i x hx)).elim
  · simpa [ht] using hT.sup_eq_top

variable [FiniteDimensional K V] [Nontrivial I]

/-- Without any relation, the coordinate projections separate two labels. -/
theorem Indecomposable.has_relation (h : Indecomposable X) (hf : Full X) :
    ker (total X) ≠ ⊥ := by
  classical
  intro hk
  obtain ⟨s,hs⟩ := (total X).exists_leftInverse_of_injective hk
  have he (i : I) (x : X i) : s x.val = Pi.single i x := by
    have ht := LinearMap.congr_fun hs (Pi.single i x)
    rwa [comp_apply, total_single, id_apply] at ht
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  let p : Module.End K V := (X i).subtype.comp ((LinearMap.proj i).comp s)
  have hp (k : I) (x : X k) : p x.val = (Pi.single (M := fun j => ↥(X j)) k x i).val := by
    change (s x.val i).val = _
    rw [he]
  have hm : Maps X X p := by
    intro k y hy
    rw [hp k ⟨y,hy⟩]
    by_cases heq : i = k
    · subst k
      rw [Pi.single_eq_same]
      exact hy
    · rw [Pi.single_eq_of_ne heq]
      exact (X k).zero_mem
  have hb : Kills X p := by
    refine ⟨hm,j,fun y hy => ?_⟩
    rw [hp j ⟨y,hy⟩, Pi.single_eq_of_ne hij]
    rfl
  have hid (x : V) (hx : x ∈ X i) : p x = x := by
    rw [hp i ⟨x,hx⟩, Pi.single_eq_same]
  exact exclude_summand i (mem_ideal hb) hid h hf
    ⟨LinearMap.id, LinearMap.id, fun _ _ ha => ha, fun _ _ ha => ha, fun _ => rfl⟩

omit [FiniteDimensional K V] [Nontrivial I] in
theorem ProperDirect.left_inverses (hd : ProperDirect X) :
    ∃ b : ∀ i, X i →ₗ[K] ker (total X), ∀ i (z : ker (total X)), b i (z.val i) = z := by
  have hh (i : I) : ∃ b : X i →ₗ[K] ker (total X),
      ∀ z : ker (total X), b (z.val i) = z := by
    let p : ker (total X) →ₗ[K] X i :=
      (LinearMap.proj i).comp (ker (total X)).subtype
    have hk : ker p = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro z hz
      apply Subtype.ext
      exact hd z.val ((total_apply X z.val).symm.trans z.property) i hz
    obtain ⟨b,hb⟩ := p.exists_leftInverse_of_injective hk
    exact ⟨b, fun z => LinearMap.congr_fun hb z⟩
  exact Classical.axiomOfChoice hh

/-- A nonzero relation supplies a spanning vector for each label. -/
theorem Indecomposable.lines (h : Indecomposable X) (hf : Full X)
    (hd : ProperDirect X) (r : ker (total X)) (hr : r ≠ 0) :
    ∀ i, X i = Submodule.span K {(r.val i).val} := by
  classical
  obtain ⟨b,hb⟩ := hd.left_inverses
  obtain ⟨u,_,hu⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule K (ker (total X))) →ₗ[K] K) (v := r) hr 1
  let a : ((i : I) → X i) →ₗ[K] V :=
    ∑ i, ((u.comp (b i)).smulRight (r.val i).val).comp (LinearMap.proj i)
  have az (z : ker (total X)) : a z.val = 0 := by
    simp only [a, sum_apply, comp_apply, proj_apply, smulRight_apply, hb]
    rw [← Finset.smul_sum, ← total_apply, show total X r.val = 0 from r.property, smul_zero]
  obtain ⟨s,hs⟩ := (total X).exists_rightInverse_of_surjective (h.spanning hf)
  let p : Module.End K V := a.comp s
  have pa (z : (i : I) → X i) : p (total X z) = a z := by
    have hz : s (total X z) - z ∈ ker (total X) := by
      rw [mem_ker, map_sub, show total X (s (total X z)) = total X z from
        LinearMap.congr_fun hs _, sub_self]
    have ht : a (s (total X z) - z) = 0 := az ⟨_,hz⟩
    rw [map_sub] at ht
    exact sub_eq_zero.mp ht
  have pp (i : I) (x : X i) : p x.val = u (b i x) • (r.val i).val := by
    have ht := pa (Pi.single i x)
    rw [total_single] at ht
    rw [ht]
    simp only [a, sum_apply, comp_apply, proj_apply, smulRight_apply]
    rw [Finset.sum_eq_single i, Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero, map_zero, zero_smul]
    · simp
  have hfix (i : I) : p (r.val i).val = (r.val i).val := by
    rw [pp, hb, hu, one_smul]
  have hm : Maps X X p := by
    intro i x hx
    rw [pp i ⟨x,hx⟩]
    exact (X i).smul_mem _ (r.val i).property
  have hi : Function.Injective p := by
    by_contra hn
    obtain ⟨n, hn'⟩ := h.nilpotent hm hn
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    have hit (k : ℕ) : (p ^ k) (r.val i).val = (r.val i).val := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hfix]
    have hzero : r.val i = 0 := Subtype.ext (by simpa [hn'] using (hit n).symm)
    exact hr ((hb i r).symm.trans (by rw [hzero, map_zero]))
  intro i
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr (r.val i).property)
  intro x hx
  refine Submodule.mem_span_singleton.mpr ⟨u (b i ⟨x,hx⟩), hi ?_⟩
  rw [map_smul, hfix, pp i ⟨x,hx⟩]

/-- A circuit consists of spanning lines with one relation, every proper
sublist direct, and ambient dimension one less than the number of labels. -/
structure Circuit (X : I → Submodule K V) : Prop where
  direct : ProperDirect X
  spanning : range (total X) = ⊤
  lines : ∀ i, finrank K (X i) = 1
  relations : finrank K (ker (total X)) = 1
  dimension : finrank K V + 1 = Fintype.card I

/-- The last classification step of Theorem 12.8. -/
theorem Indecomposable.circuit (h : Indecomposable X) (hf : Full X)
    (hd : ProperDirect X) : Circuit X := by
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h.has_relation hf)
  let r : ker (total X) := ⟨x,hx⟩
  have hr : r ≠ 0 := fun he => hne (congrArg Subtype.val he)
  have hlines := h.lines hf hd r hr
  have hdim (i : I) : finrank K (X i) = 1 := by
    have hi : (r.val i).val ≠ 0 := by
      intro he
      exact hne (hd x ((total_apply X x).symm.trans hx) i (Subtype.ext he))
    rw [hlines i, finrank_span_singleton hi]
  have hker : ker (total X) = Submodule.span K {x} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    intro y hy
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
      (show (y i).val ∈ Submodule.span K {(r.val i).val} from
        (hlines i) ▸ (y i).property)
    refine Submodule.mem_span_singleton.mpr ⟨a, sub_eq_zero.mp ?_⟩
    refine hd _ ?_ i ?_
    · rw [← total_apply, map_sub, map_smul, show total X x = 0 from hx,
        show total X y = 0 from hy, smul_zero, sub_zero]
    · rw [Pi.sub_apply, Pi.smul_apply]
      exact sub_eq_zero.mpr (Subtype.ext ha)
  have hrel : finrank K (ker (total X)) = 1 := by
    rw [hker, finrank_span_singleton hne]
  refine ⟨hd,h.spanning hf,hdim,hrel,?_⟩
  have H := (total X).finrank_range_add_finrank_ker
  rw [h.spanning hf, finrank_top, hrel, finrank_pi_fintype] at H
  simpa [hdim] using H

end TensorSummands
