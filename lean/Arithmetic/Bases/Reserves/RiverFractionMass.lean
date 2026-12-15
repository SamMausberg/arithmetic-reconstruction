import Arithmetic.Bases.Reserves.RiverPairDef
/-!
# Masses and integral block sums
-/
noncomputable section
namespace Rota.Girth.River.Fraction
open Set Matroid
open scoped Classical

variable {α ι β : Type*} [Fintype α] [Fintype ι] [Fintype β]
    {M : Matroid α} {c : α → ι} {x y : α → ℝ} {U V F : Set α}

def mass (x : α → ℝ) (U : Set α) := ∑ e ∈ U.toFinset, x e

@[simp] lemma mass_empty (x : α → ℝ) : mass x ∅ = 0 := by simp [mass]
@[simp] lemma mass_univ (x : α → ℝ) : mass x univ = ∑ e, x e := by simp [mass]
@[simp] lemma mass_single (x : α → ℝ) (e : α) : mass x {e} = x e := by simp [mass]

lemma mass_eq (x : α → ℝ) (U V : Set α) :
    mass x (U ∩ V) + mass x (U ∪ V) = mass x U + mass x V := by
  unfold mass
  rw [toFinset_inter,toFinset_union,add_comm]
  exact Finset.sum_union_inter

lemma mass_diff (x : α → ℝ) (h : U ⊆ V) :
    mass x (V \ U) = mass x V - mass x U := by
  unfold mass
  rw [toFinset_diff,Finset.sum_sdiff_eq_sub (by simpa using h)]

lemma mass_parts (x : α → ℝ) (c : α → ι) (U : Set α) :
    ∑ i, mass x (fiber c i ∩ U) = mass x U := by
  unfold mass
  rw [← Finset.sum_fiberwise U.toFinset c x]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext e
  simp [fiber,and_comm]

lemma mass_rows (x : α → ℝ) (c : α → ι) :
    ∑ i, mass x (fiber c i) = mass x univ := by simpa using mass_parts x c univ

def fractional (x : α → ℝ) : Set α := {e | ¬ ∃ z : ℤ, x e = ↑z}

def whole (x : α → ℝ) (U : Set α) := ∃ z : ℤ, mass x U = ↑z

lemma whole.diff (hU : whole x U) (hV : whole x V) (hs : U ⊆ V) : whole x (V \ U) := by
  obtain ⟨a,ha⟩ := hU
  obtain ⟨b,hb⟩ := hV
  exact ⟨b-a,by rw [mass_diff _ hs,ha,hb,Int.cast_sub]⟩

lemma whole.of_no_fraction (h : ∀ e ∈ U, e ∉ fractional x) : whole x U := by
  have he : ∀ e, ∃ z : ℤ, e ∈ U → x e = ↑z := by
    intro e
    by_cases hm : e ∈ U
    · obtain ⟨a,ha⟩ := not_not.mp (h e hm)
      exact ⟨a,fun _ ↦ ha⟩
    exact ⟨0,fun h' ↦ (hm h').elim⟩
  choose z hz using he
  refine ⟨∑ e ∈ U.toFinset, z e,?_⟩
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl (fun e he ↦ hz e (mem_toFinset.mp he))

lemma whole.at_least_two (h : whole x U) (hn : (U ∩ fractional x).Nonempty) :
    2 ≤ (U ∩ fractional x).ncard := by
  have hp := (ncard_pos (s:=U ∩ fractional x)).mpr hn
  by_contra! hc
  obtain ⟨e,he⟩ := ncard_eq_one.mp (show (U ∩ fractional x).ncard = 1 by omega)
  have h0 := whole.of_no_fraction (x:=x) (U:=U \ (U ∩ fractional x))
    (fun a ha hh ↦ ha.2 ⟨ha.1,hh⟩)
  have h1 := h0.diff h diff_subset
  rw [diff_diff_cancel_left (show U ∩ fractional x ⊆ U from inter_subset_left),he] at h1
  have hm : e ∈ fractional x := (show e ∈ U ∩ fractional x by rw [he]; simp).2
  exact hm (by simpa [whole] using h1)

lemma active_count (c : α → ι) (hj : ∀ i ∈ c '' fractional x, whole x (fiber c i)) :
    2 * Fintype.card (c '' fractional x) ≤ (fractional x).ncard := by
  have hh := Finset.sum_le_sum (s:=(c '' fractional x).toFinset)
    (f:=fun _ ↦ 2) (g:=fun i ↦ (fiber c i ∩ fractional x).ncard) (by
      intro i hi
      have hmi := mem_toFinset.mp hi
      apply (hj i hmi).at_least_two
      obtain ⟨e,he,rfl⟩ := hmi
      exact ⟨e,rfl,he⟩)
  rw [Finset.sum_const,Set.toFinset_card,smul_eq_mul,mul_comm] at hh
  refine hh.trans (le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) ?_)
  rw [Regular.count_all _ c]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [inter_comm]
  rfl

omit [Fintype ι] in
lemma inactive (c : α → ι) (y : α → ℝ) (hy : ∀ e ∉ F, y e = 0)
    (i : ι) (hi : i ∉ c '' F) : mass y (fiber c i) = 0 := by
  apply Finset.sum_eq_zero
  exact fun e he ↦ hy e (fun h ↦ hi ⟨e,h,(show e ∈ fiber c i from mem_toFinset.mp he)⟩)

lemma active_total (c : α → ι) (y : α → ℝ) (hy : ∀ e ∉ F, y e = 0) :
    ∑ i : c '' F, mass y (fiber c i.val) = mass y univ := by
  rw [← mass_rows y c,← Finset.sum_subtype (c '' F).toFinset
    (p:=fun i ↦ i ∈ c '' F) (fun i ↦ mem_toFinset) (fun i ↦ mass y (fiber c i))]
  exact Fintype.sum_subset (fun i hi ↦ mem_toFinset.mpr (by_contra fun h ↦ hi (inactive c y hy i h)))

end Rota.Girth.River.Fraction
