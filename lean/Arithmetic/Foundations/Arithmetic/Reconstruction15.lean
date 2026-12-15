import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Testing graphs and simultaneous bounds

For finite modules, a live branch of an existential Boolean formula
remains sound after forgetting all its inequations. A single branch
is then complete. The linear test of the output row works for an
arbitrary algebra over a field, with no commutativity hypothesis.
-/

namespace Reconstruction15
open Finset

section Branches

variable {P I : Type*}

/-- Points include their ambient modules. The predicate live is a projected
Boolean branch. Its relaxation retains only the equations with the very
same hidden variables. The last hypothesis adds an arbitrary solution
of the equations to a genuine solution, preserving all inequations. -/
theorem one_branch [Fintype I] (sum : P → P → P)
    (graph : P → Prop) (live relax : I → P → Prop)
    (start : ∃ x, graph x)
    (direct : ∀ x y, graph (sum x y) ↔ graph x ∧ graph y)
    (accept : ∀ x, graph x ↔ ∃ i, live i x)
    (drop : ∀ i x, live i x → relax i x)
    (split : ∀ i x y, relax i (sum x y) → relax i x ∧ relax i y)
    (keep : ∀ i x y, live i x → relax i y → live i (sum x y)) :
    ∃ i, ∀ x, graph x ↔ relax i x := by
  classical
  have find (S : Finset I) : ∃ c, graph c ∧
      ∀ i ∈ S, relax i c → ∀ x, graph x → relax i x := by
    induction S using Finset.induction_on with
    | empty => obtain ⟨x,h⟩ := start; exact ⟨x,h,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨c,hc,h⟩ := ih
      by_cases all : ∀ x, graph x → relax i x
      · refine ⟨c,hc,?_⟩
        intro j hj a
        rcases mem_insert.mp hj with rfl | hj
        · exact all
        exact h j hj a
      · simp only [not_forall] at all
        obtain ⟨v,hv,bad⟩ := all
        refine ⟨sum c v, (direct _ _).mpr ⟨hc,hv⟩,?_⟩
        intro j hj a
        rcases mem_insert.mp hj with rfl | hj
        · exact (bad (split _ _ _ a).2).elim
        exact h j hj (split _ _ _ a).1
  obtain ⟨c,hc,h⟩ := find univ
  obtain ⟨i,hi⟩ := (accept c).mp hc
  refine ⟨i,fun x => ⟨h i (mem_univ _) (drop i c hi) x,fun hx => ?_⟩⟩
  exact ((direct _ _).mp ((accept _).mpr ⟨i,keep i c x hi hx⟩)).2

end Branches

section Rows

variable {D I J : Type*} [Ring D] [Fintype J]

/-- Test row membership on the dual of the regular quotient.
Evaluating the equation at d multiplies the entries by d on the left. -/
theorem row_criterion (K : Type*) [Field K] [Algebra K D] (R : I → J → D)
    (a : J → D) :
    a ∈ Submodule.span D (Set.range R) ↔
    ∀ z : J → Module.Dual K D,
      (∀ i (d : D), ∑ j, z j (d * R i j) = 0) →
      ∀ d : D, ∑ j, z j (d * a j) = 0 := by
  classical
  constructor
  · intro ha z hz
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact hz i
    | zero => simp
    | add x y _ _ hx hy =>
      intro d
      simp only [Pi.add_apply, mul_add, map_add, sum_add_distrib, hx d, hy d, add_zero]
    | smul b x _ hx =>
      intro d
      simpa only [Pi.smul_apply, smul_eq_mul, ← mul_assoc] using hx (d * b)
  · intro test
    let W := (Submodule.span D (Set.range R)).restrictScalars K
    have mem : a ∈ W.dualAnnihilator.dualCoannihilator := by
      apply (Submodule.mem_dualCoannihilator _).mpr
      intro φ hφ
      let z : J → Module.Dual K D :=
        fun j => φ.comp (LinearMap.single K (fun _ : J => D) j)
      have pair (x : J → D) (d : D) : ∑ j, z j (d * x j) = φ (d • x) := by
        simp only [z, LinearMap.comp_apply, LinearMap.single_apply, ← map_sum]
        exact congrArg φ (Finset.univ_sum_single (d • x))
      have hz (i : I) (d : D) : ∑ j, z j (d * R i j) = 0 := by
        rw [pair]
        apply (Submodule.mem_dualAnnihilator φ).mp hφ
        exact Submodule.smul_mem (Submodule.span D (Set.range R)) d
          (Submodule.subset_span (Set.mem_range_self i))
      simpa only [pair, one_smul] using test z hz 1
    rw [Subspace.dualAnnihilator_dualCoannihilator_eq] at mem
    exact mem

/-- A single constituent detects every output admitting the same
nonzero marked image. The auxiliary module may vary freely. -/
theorem marked {V : Type*} [AddCommGroup V] [Module D V]
    (a : J → D) (unit : ∑ i, a i = 1) {s : V} (hs : s ≠ 0) :
    ∃ i, ∀ {W : Type} [AddCommGroup W] [Module D W] (w : W) (f : W →ₗ[D] V),
      f w = s → a i • w ≠ 0 := by
  have hi : ∃ i, a i • s ≠ 0 := by
    by_contra! h
    apply hs
    calc
      s = (∑ i, a i) • s := by rw [unit,one_smul]
      _ = 0 := by simp [Finset.sum_smul, h]
  obtain ⟨i,h⟩ := hi
  refine ⟨i,?_⟩
  intro W _ _ w f hf hw
  apply h
  rw [← hf, ← map_smul, hw, map_zero]

end Rows

section Valuations

variable {I J E : Type*} [Fintype I] [Fintype J] [Nonempty J]

/-- After clearing denominators, each output has a finite list of
minor orders. An entry with zero minor ideal can be replaced by
a sufficiently large cost, since the empty minor is available.
The hypothesis productBound is the integral closure bound on products
of the selected minor ideals. Its conclusion must use the same
valuation for the whole weighted sum, even after maximizing each
summand over its minor sizes. -/
theorem common_valuation
    (gain cost : I → J → ℤ) (order : E → I → J → ℤ)
    (weight : I → ℤ) (hw : ∀ i, 0 ≤ weight i)
    (productBound : ∀ choose : I → J, ∃ e,
      ∑ i, weight i * order e i (choose i) ≤
      ∑ i, weight i * cost i (choose i)) :
    ∃ e, ∑ i, weight i * univ.sup' univ_nonempty (fun j => gain i j - cost i j) ≤
         ∑ i, weight i * univ.sup' univ_nonempty (fun j => gain i j - order e i j) := by
  classical
  have attains (i : I) :
      ∃ j, univ.sup' univ_nonempty (fun j => gain i j - cost i j) = gain i j - cost i j := by
    obtain ⟨j,hj,high⟩ := exists_max_image univ (fun j => gain i j - cost i j) univ_nonempty
    exact ⟨j, le_antisymm (sup'_le _ _ high) (le_sup' (fun j => gain i j - cost i j) hj)⟩
  choose choose hc using attains
  obtain ⟨e,he⟩ := productBound choose
  refine ⟨e,?_⟩
  calc
    _ = ∑ i, weight i * (gain i (choose i) - cost i (choose i)) :=
      sum_congr rfl fun i _ => congrArg (weight i * ·) (hc i)
    _ ≤ ∑ i, weight i * (gain i (choose i) - order e i (choose i)) := by
      simp only [mul_sub,sum_sub_distrib]
      exact sub_le_sub_left he _
    _ ≤ _ := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_sup' (fun j => gain i j - order e i j) (mem_univ (choose i))) (hw i)

end Valuations

end Reconstruction15
