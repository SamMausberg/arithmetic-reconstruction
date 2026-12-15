import Arithmetic.Rank.Expansion.RankExpanderWeights
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
A greedy rank-revealing minor. The row functionals are read in
decreasing order of singular values.
-/

noncomputable section
namespace RankExpander

open Finset Module
variable {n r : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

def flag (l : Fin n → W →ₗ[ℂ] ℂ) (k : ℕ) : Submodule ℂ W where
  carrier := {x | ∀ i, i.val < k → l i x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro c x hx i hi
    rw [map_smul,hx i hi,smul_zero]

lemma mem_flag {l : Fin n → W →ₗ[ℂ] ℂ} {k} {x : W} :
    x ∈ flag l k ↔ ∀ i, i.val < k → l i x = 0 := Iff.rfl

@[simp] lemma flag_zero (l : Fin n → W →ₗ[ℂ] ℂ) :
    flag l 0 = ⊤ := by
  ext x
  simp [mem_flag]

lemma flag_succ (l : Fin n → W →ₗ[ℂ] ℂ) (i : Fin n) :
    flag l (i.val+1) = flag l i.val ⊓ LinearMap.ker (l i) := by
  ext x
  rw [Submodule.mem_inf,mem_flag,mem_flag,LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega),h i (by omega)⟩
  · rintro ⟨h1,h2⟩ j hj
    by_cases he : j = i
    · exact he ▸ h2
    · exact h1 j (by omega)

open scoped Classical in
def pivots (l : Fin n → W →ₗ[ℂ] ℂ) : Finset (Fin n) :=
  univ.filter fun i => flag l (i.val+1) ≠ flag l i.val

lemma mem_pivots {l : Fin n → W →ₗ[ℂ] ℂ} {i : Fin n} :
    i ∈ pivots l ↔ flag l (i.val+1) ≠ flag l i.val := by
  classical
  simp [pivots]

variable [FiniteDimensional ℂ W]

lemma drop_one {l : Fin n → W →ₗ[ℂ] ℂ} {i : Fin n} (hi : i ∈ pivots l) :
    finrank ℂ (flag l (i.val+1)) + 1 = finrank ℂ (flag l i.val) := by
  have hlt : flag l (i.val+1) < flag l i.val :=
    lt_of_le_of_ne (by rw [flag_succ]; exact inf_le_left) (mem_pivots.mp hi)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (flag l i.val) (LinearMap.ker (l i))
  rw [← flag_succ] at h2
  have h3 := (flag l i.val ⊔ LinearMap.ker (l i) : Submodule ℂ W).finrank_le
  have h4 := (l i).finrank_range_add_finrank_ker
  have h5 := (LinearMap.range (l i)).finrank_le
  rw [Module.finrank_self] at h5
  omega

omit [FiniteDimensional ℂ W] in
lemma pivots_separate {l : Fin n → W →ₗ[ℂ] ℂ} (h : ∀ x, (∀ i, l i x = 0) → x = 0)
    {x : W} (hx : ∀ i ∈ pivots l, l i x = 0) : x = 0 := by
  have hh : ∀ k ≤ n, x ∈ flag l k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hm := ih (by omega)
      let i : Fin n := ⟨k,hk⟩
      by_cases hi : i ∈ pivots l
      · rw [show k+1 = i.val+1 from rfl,flag_succ]
        exact ⟨hm, hx i hi⟩
      · rw [mem_pivots,not_ne_iff] at hi
        rw [show k+1 = i.val+1 from rfl,hi]
        exact hm
  exact h x (fun i => mem_flag.mp (hh n le_rfl) i i.isLt)

lemma pivots_tail {l : Fin n → W →ₗ[ℂ] ℂ} (h : ∀ x, (∀ i, l i x = 0) → x = 0)
    (k : ℕ) (hk : k ≤ n) :
    ((pivots l).filter (fun i => k ≤ i.val)).card = finrank ℂ (flag l k) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    have hz : flag l n = ⊥ :=
      bot_unique fun x hx => (Submodule.mem_bot ℂ).mpr (h x (fun i => mem_flag.mp hx i i.isLt))
    have he : (pivots l).filter (fun i => n ≤ i.val) = ∅ := by
      ext i
      simp [i.isLt.not_ge]
    rw [he,card_empty]
    exact ((congrArg (fun Z : Submodule ℂ W => finrank ℂ Z) hz).trans (finrank_bot ℂ W)).symm
  | of_succ k hk ih =>
    let i : Fin n := ⟨k,hk⟩
    by_cases hi : i ∈ pivots l
    · have he : (pivots l).filter (fun j => k ≤ j.val) =
          insert i ((pivots l).filter (fun j => k+1 ≤ j.val)) := by
        ext j
        simp only [mem_filter,mem_insert]
        by_cases hj : j = i
        · subst j
          simp [hi,i]
        · rw [or_iff_right hj]
          have hn : j.val ≠ k := fun he => hj (Fin.ext he)
          rw [show k ≤ j.val ↔ k+1 ≤ j.val by omega]
      have hn : i ∉ (pivots l).filter (fun j => k+1 ≤ j.val) := by simp [i]
      rw [he,card_insert_of_notMem hn,ih]
      exact drop_one hi
    · have he : (pivots l).filter (fun j => k ≤ j.val) =
          (pivots l).filter (fun j => k+1 ≤ j.val) := by
        ext j
        simp only [mem_filter]
        by_cases hj : j = i
        · subst j
          simp [hi]
        · have hn : j.val ≠ k := fun he => hj (Fin.ext he)
          rw [show k ≤ j.val ↔ k+1 ≤ j.val by omega]
      rw [he,ih]
      rw [mem_pivots,not_ne_iff] at hi
      exact congrArg (fun X : Submodule ℂ W => finrank ℂ X) hi

theorem greedy {l : Fin n → W →ₗ[ℂ] ℂ} (h : ∀ x, (∀ i, l i x = 0) → x = 0)
    (hr : finrank ℂ W = r) :
    ∃ f : Fin r → Fin n,
      (∀ x, (∀ j, l (f j) x = 0) → x = 0) ∧
      ∀ i, (univ.filter (fun j => i ≤ f j)).card = finrank ℂ (flag l i.val) := by
  classical
  have hc : (pivots l).card = r := by
    have h0 := pivots_tail h 0 (Nat.zero_le n)
    have h1 := congrArg (fun Z : Submodule ℂ W => finrank ℂ Z) (flag_zero l)
    simpa using h0.trans (h1.trans (finrank_top ℂ W |>.trans hr))
  let e : Fin r ≃ ↥(pivots l) := Fintype.equivOfCardEq (by simp [hc])
  refine ⟨fun j => (e j).val,?_,?_⟩
  · intro x hx
    apply pivots_separate h
    intro i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    simpa only [hj] using hx j
  · intro i
    rw [← pivots_tail h i.val i.isLt.le]
    apply card_bij (fun j _ => (e j).val)
    · intro j hj
      exact mem_filter.mpr ⟨(e j).property,(mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ he
      exact e.injective (Subtype.ext he)
    · intro j hj
      obtain ⟨h1,h2⟩ := mem_filter.mp hj
      obtain ⟨k,hk⟩ := e.surjective ⟨j,h1⟩
      refine ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · change i ≤ (e k).val
        rw [hk]
        exact h2
      · rw [hk]

end RankExpander
