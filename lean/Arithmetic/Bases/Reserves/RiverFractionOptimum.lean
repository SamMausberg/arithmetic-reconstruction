import Arithmetic.Bases.Reserves.RiverFractionTight
import Arithmetic.Bases.Reserves.RiverMinimax
/-!
# Integral maximizers of weighted sums over two rank polytopes
-/
noncomputable section
namespace Rota.Girth.River.Fraction
open Set Matroid
open scoped Classical

variable {α ι β : Type*} [Fintype α] [Fintype ι] [Fintype β]
    {M : Matroid α} {c : α → ι} {x y : α → ℝ} {U V F : Set α}

open Filter Topology Prices
variable {r s : Rank α}

def along (x y : α → ℝ) (t : ℝ) (e : α) := x e + t * y e

lemma mass_along (x y : α → ℝ) (t : ℝ) (U : Set α) :
    mass (along x y t) U = mass x U + t * mass y U := by
  simp [mass,along,Finset.sum_add_distrib,Finset.mul_sum]

lemma Fits.perturb (h : Fits r x) (h0 : ∀ e, x e = 0 → y e = 0)
    (ht : ∀ U, Tight r x U → mass y U = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, Fits r (along x y t) := by
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ e, 0 ≤ along x y t e := by
    rw [eventually_all]
    intro e
    rcases (h.nonneg e).eq_or_lt with he|he
    · exact Eventually.of_forall (fun t ↦ by simp [along,h0 e he.symm,he.symm])
    have hc : Continuous (fun t ↦ along x y t e) := by unfold along; fun_prop
    exact (continuousAt_const.eventually_lt (hc.continuousAt (x:=0))
      (show 0 < along x y 0 e by simpa [along] using he)).mono (fun _ ht ↦ ht.le)
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, ∀ U, mass (along x y t) U ≤ r.val U := by
    rw [eventually_all]
    intro U
    rcases (h.cap U).eq_or_lt with he|he
    · exact Eventually.of_forall (fun t ↦ by rw [mass_along,ht U he,he]; simp)
    have hc : Continuous (fun t ↦ mass (along x y t) U) := by simp_rw [mass_along]; fun_prop
    exact ((hc.continuousAt (x:=0)).eventually_lt continuousAt_const
      (show mass (along x y 0) U < (r.val U : ℝ) by simpa [mass_along] using he)).mono
        (fun _ ht ↦ ht.le)
  filter_upwards [h1,h2] with t ha hb
  refine ⟨ha,hb,?_⟩
  unfold Tight
  rw [mass_along,ht _ h.total,mul_zero,add_zero]
  exact h.total

def polytope (r : Rank α) := {x | Fits r x}

lemma compact (r : Rank α) : IsCompact (polytope r) := by
  apply IsCompact.of_isClosed_subset (s:=Icc (0 : α → ℝ) 1) isCompact_Icc
  · have hp : polytope r = Ici 0 ∩ (⋂ U, {x | mass x U ≤ r.val U}) ∩
        {x | mass x univ = r.val univ} := by
      ext x
      simp only [polytope,mem_setOf,mem_inter_iff,mem_iInter,mem_Ici]
      exact ⟨fun h ↦ ⟨⟨h.nonneg,h.cap⟩,h.total⟩,fun h ↦ ⟨h.1.1,h.1.2,h.2⟩⟩
    rw [hp]
    refine (isClosed_Ici.inter (isClosed_iInter ?_)).inter ?_
    · intro U
      exact isClosed_le (by unfold mass; fun_prop) continuous_const
    exact isClosed_eq (by unfold mass; fun_prop) continuous_const
  intro x hx
  change Fits r x at hx
  exact ⟨hx.nonneg,hx.upper⟩

lemma price_along (w x y : α → ℝ) (t : ℝ) :
    price w (along x y t) = price w x + t * price w y := by
  simp [price,along,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]

def energy (x : α → ℝ) := ∑ e, (x e)^2

lemma gain (x : α → ℝ) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    energy x + energy x < energy (along x y t) + energy (along x y (-t)) := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp hy
  unfold energy
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum ?_ ⟨e,Finset.mem_univ e,?_⟩
  · intro f _
    unfold along
    nlinarith [sq_nonneg (t * y f)]
  change y e ≠ 0 at he
  unfold along
  nlinarith [sq_pos_of_ne_zero (mul_ne_zero ht.ne' he)]

lemma optimal (h : Fits r x) (g : Fits s x) (w : α → ℝ) :
    ∃ z : α → ℝ, Fits r z ∧ Fits s z ∧ price w x ≤ price w z ∧ ¬ (fractional z).Nonempty := by
  let K := polytope r ∩ polytope s
  have hk : IsCompact K := (compact r).inter_right (compact s).isClosed
  have hc : Continuous (price w) := by unfold price; fun_prop
  obtain ⟨a,ha,hm⟩ := hk.exists_isMaxOn ⟨x,h,g⟩ hc.continuousOn
  let J := K ∩ {z | price w z = price w a}
  have hj : IsCompact J := hk.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨z,hz,hmax⟩ := hj.exists_isMaxOn ⟨a,ha,rfl⟩
    (show Continuous energy from by unfold energy; fun_prop).continuousOn
  have he : price w z = price w a := hz.2
  have hr : Fits r z := hz.1.1
  have hs : Fits s z := hz.1.2
  refine ⟨z,hr,hs,(show price w x ≤ price w a from hm ⟨h,g⟩).trans_eq he.symm,?_⟩
  intro h0
  obtain ⟨y,hy⟩ := hr.movable hs h0
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp
    ((hr.perturb hy.zeros hy.left).and (hs.perturb hy.zeros hy.right))
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have hu : along z y t ∈ K := hball (by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; exact half_lt_self hε)
  have hv : along z y (-t) ∈ K := hball (by
    rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos ht]; exact half_lt_self hε)
  have h1 : price w (along z y t) ≤ price w a := hm hu
  have h2 : price w (along z y (-t)) ≤ price w a := hm hv
  have h3 : price w (along z y t) + price w (along z y (-t)) = price w a + price w a := by
    rw [price_along,price_along,he]; ring
  have h4 : energy (along z y t) ≤ energy z := hmax ⟨hu,by change price w _ = _; linarith⟩
  have h5 : energy (along z y (-t)) ≤ energy z := hmax ⟨hv,by change price w _ = _; linarith⟩
  exact (gain z hy.ne ht).not_ge (add_le_add h4 h5)

end Rota.Girth.River.Fraction
