import Arithmetic.Bases.Reserves.RiverFractionOptimum
/-!
# Two-rank fractional decomposition and the matroid corollary
-/
noncomputable section
namespace Rota.Girth.River.Fraction
open Set Matroid
open scoped Classical

variable {α ι β : Type*} [Fintype α] [Fintype ι] [Fintype β]
    {M : Matroid α} {c : α → ι} {x y : α → ℝ} {U V F : Set α}

open Prices Pivot
variable {r s : Rank α}

def vec (U : Set α) (e : α) : ℝ := if e ∈ U then 1 else 0

lemma integral (h : Fits r x) (hn : ¬ (fractional x).Nonempty) :
    ∃ U, vec U = x := by
  refine ⟨{e | x e = 1},?_⟩
  funext e
  have he : ∃ z : ℤ, x e = ↑z := by_contra fun hh ↦ hn ⟨e,hh⟩
  obtain ⟨z,hz⟩ := he
  have h0 := h.nonneg e
  have h1 := h.upper e
  rw [hz] at h0 h1
  have h0' : 0 ≤ z := by exact_mod_cast h0
  have h1' : z ≤ 1 := by exact_mod_cast h1
  rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;> simp [vec,hz]

lemma vec_mass (U V : Set α) : mass (vec U) V = (U ∩ V).ncard := by
  unfold mass vec
  rw [Finset.sum_boole,ncard_eq_toFinset_card']
  congr 2
  ext e
  simp [and_comm]

lemma vec_card (h : Fits r (vec U)) : U.ncard = r.val univ := by
  have ht := h.total
  unfold Tight at ht
  rw [vec_mass, inter_univ] at ht
  exact_mod_cast ht

lemma vec_full (h : Fits r (vec U)) : U.ncard = r.val U := by
  have hc := h.cap U
  rw [vec_mass, inter_self] at hc
  exact le_antisymm (by exact_mod_cast hc) (r.bound U)

/-- Every common feasible point is an average of common integral points.
A predicate P on subsets can be chosen to record any desired interpretation
of the integral points. -/
theorem decomposition (h : Fits r x) (g : Fits s x)
    (P : Set α → Prop) [DecidablePred P] (hp : ∀ U, Fits r (vec U) → Fits s (vec U) → P U)
    (hc : ∀ U, P U → U.ncard = r.val univ) :
    ∃ μ : Law {U // P U}, ∀ e, μ.avg (fun a ↦ vec a.val e) = x e := by
  let S : {U // P U} → α → ℝ := fun a e ↦ vec a.val e - x e
  have hw : ∀ w : α → ℝ, (∀ e, 0 ≤ w e) → ∃ a, 0 ≤ price w (S a) := by
    intro w _
    obtain ⟨z,hr,hs,hw,hz⟩ := optimal h g w
    obtain ⟨U,rfl⟩ := integral hr hz
    refine ⟨⟨U,hp U hr hs⟩,?_⟩
    simpa [S,price,mul_sub,Finset.sum_sub_distrib] using sub_nonneg.mpr hw
  obtain ⟨μ,hμ⟩ := minimax S hw
  let X := fun e ↦ μ.avg (fun a ↦ vec a.val e)
  have hle : ∀ e, x e ≤ X e := by
    intro e
    have hh := hμ e
    unfold S at hh
    rw [Law.avg_sub,Law.avg_const,sub_nonneg] at hh
    exact hh
  have hsum : ∑ e, X e = ∑ e, x e := by
    have he : ∀ a : {U // P U}, ∑ e, vec a.val e = ∑ e, x e := by
      intro a
      rw [← mass_univ,← mass_univ,vec_mass,inter_univ,hc _ a.property]
      exact h.total.symm
    unfold X
    rw [← Law.avg_sum μ Finset.univ (fun e a ↦ vec a.val e)]
    exact (μ.avg_congr he).trans (μ.avg_const _)
  refine ⟨μ,?_⟩
  intro e
  apply le_antisymm _ (hle e)
  by_contra! hh
  exact hsum.symm.not_lt (Finset.sum_lt_sum (fun f _ ↦ hle f) ⟨e,Finset.mem_univ _,hh⟩)

def mat (M : Matroid α) : Rank α where
  val := rk M
  bound U := by
    have he := M.eRk_le_encard U
    rw [← eRk_cast,← (toFinite U).cast_ncard_eq] at he
    exact_mod_cast he
  submod := Power.submodular M

lemma mat_base (h : Fits (mat M) (vec U)) : M.IsBase U := by
  have hfull : U.ncard = rk M U := vec_full h
  have hsize : U.ncard = rk M univ := vec_card h
  have hi : M.Indep U := by
    rw [Matroid.indep_iff_eRk_eq_encard,← eRk_cast,← hfull,(toFinite U).cast_ncard_eq]
  apply hi.isBase_of_eRk_ge (toFinite _)
  rw [M.eRank_def,← eRk_cast,← eRk_cast,← hfull,hsize]
  exact_mod_cast rk_mono M (subset_univ M.E)

omit [Fintype α] in
lemma base_size (h : M.IsBase U) : U.ncard = rk M univ := by
  rw [← rk_of_indep h.indep,← rk_closure M U,h.closure_eq]
  simp [rk]

/-- Finite matroid intersection, in the common-base polytope form. -/
theorem matroid_intersection {N : Matroid α} (h : Fits (mat M) x) (g : Fits (mat N) x) :
    ∃ μ : Law {U // M.IsBase U ∧ N.IsBase U}, ∀ e, μ.avg (fun a ↦ vec a.val e) = x e :=
  decomposition h g (fun U ↦ M.IsBase U ∧ N.IsBase U) (fun _ a b ↦ ⟨mat_base a,mat_base b⟩) (fun _ h ↦ base_size h.1)

end Rota.Girth.River.Fraction
