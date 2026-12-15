import Arithmetic.Rank.Expansion.RankExpanderIncidence

/-!
A tuple of arrows between spaces of different dimensions. The incoming
mass is constant on the target and the outgoing mass constant on the
source. The resulting block tuple need not be balanced.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V W ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

abbrev Pair (V W : Type*) := WithLp 2 (V × W)
def pair (x : V) (y : W) : Pair V W := WithLp.toLp 2 (x,y)
def diag (A : End ℂ V) (B : End ℂ W) : End ℂ (Pair V W) := A.prodMap B
def arrow (T : V →ₗ[ℂ] W) : End ℂ (Pair V W) :=
  (LinearMap.inr ℂ V W).comp (T.comp (LinearMap.fst ℂ V W))
def arrows (T : ι → V →ₗ[ℂ] W) := fun i => arrow (T i)

lemma arrow_adj (T : V →ₗ[ℂ] W) (z : Pair V W) :
    (arrow T).adjoint z = pair (T.adjoint z.snd) (0 : W) := by
  apply ext_inner_right ℂ
  intro w
  rw [LinearMap.adjoint_inner_left,WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪z.fst, (0 : V)⟫_ℂ + ⟪z.snd,T w.fst⟫_ℂ =
    ⟪T.adjoint z.snd,w.fst⟫_ℂ + ⟪(0 : W),w.snd⟫_ℂ
  rw [LinearMap.adjoint_inner_left,inner_zero_right,inner_zero_left,zero_add,add_zero]

lemma rk_diag (A : End ℂ V) (B : End ℂ W) : rk (diag A B) = rk A + rk B := by
  let F : LinearMap.range A × LinearMap.range B →ₗ[ℂ] Pair V W :=
    (LinearMap.range A).subtype.prodMap (LinearMap.range B).subtype
  have hf : Function.Injective F := by
    intro x y he
    exact Prod.ext (Subtype.ext (congrArg (fun z : Pair V W => z.fst) he))
      (Subtype.ext (congrArg (fun z : Pair V W => z.snd) he))
  have hr : LinearMap.range (diag A B) = LinearMap.range F := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨(⟨_,LinearMap.mem_range_self A x.fst⟩,⟨_,LinearMap.mem_range_self B x.snd⟩),rfl⟩
    · rintro _ ⟨⟨⟨_,x,rfl⟩,⟨_,y,rfl⟩⟩,rfl⟩
      exact ⟨pair x y,rfl⟩
  rw [rk,hr,LinearMap.finrank_range_of_inj hf,finrank_prod]
  rfl

variable [Fintype ι] {T : ι → V →ₗ[ℂ] W} {a b : ℝ}

structure ArrowMass (T : ι → V →ₗ[ℂ] W) (a b : ℝ) : Prop where
  source : ∀ x, (∑ i, (T i).adjoint (T i x)) = (a:ℂ) • x
  target : ∀ y, (∑ i, T i ((T i).adjoint y)) = (b:ℂ) • y

lemma ArrowMass.incoming (h : ArrowMass T a b) (v : Pair V W) :
    RankExpander.incoming (arrows T) v = pair (0 : V) ((b:ℂ) • v.snd) := by
  rw [RankExpander.incoming,LinearMap.sum_apply]
  simp only [arrows,Module.End.mul_apply,arrow_adj]
  apply Prod.ext
  · change (LinearMap.fst ℂ V W) _ = 0
    rw [map_sum]
    exact sum_eq_zero fun i _ => rfl
  · change (LinearMap.snd ℂ V W) _ = (b:ℂ) • v.snd
    rw [map_sum]
    exact h.target _

lemma ArrowMass.outgoing (h : ArrowMass T a b) (v : Pair V W) :
    RankExpander.outgoing (arrows T) v = pair ((a:ℂ) • v.fst) (0 : W) := by
  rw [RankExpander.outgoing,LinearMap.sum_apply]
  simp only [arrows,Module.End.mul_apply,arrow_adj]
  apply Prod.ext
  · change (LinearMap.fst ℂ V W) _ = (a:ℂ) • v.fst
    rw [map_sum]
    exact h.source _
  · change (LinearMap.snd ℂ V W) _ = 0
    rw [map_sum]
    exact sum_eq_zero fun i _ => rfl

lemma ArrowMass.diag_commute (h : ArrowMass T a b) (A : End ℂ V) (B : End ℂ W) :
    Commute (diag A B) (moment (arrows T)) := by
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply,Module.End.mul_apply,moment,LinearMap.sub_apply,LinearMap.sub_apply,
    h.incoming,h.incoming,h.outgoing,h.outgoing,map_sub]
  apply Prod.ext
  · change A 0 - A ((a : ℂ) • v.fst) = 0 - (a : ℂ) • A v.fst
    rw [map_zero,map_smul]
  · change B ((b : ℂ) • v.snd) - B 0 = (b : ℂ) • B v.snd - 0
    rw [map_zero,map_smul]

lemma ArrowMass.row_bound (h : ArrowMass T a b) (hb : 0 ≤ b) :
    RowBound (arrows T) b := by
  intro v
  have he : (∑ i, ‖(arrows T i).adjoint v‖ ^ 2) =
      (⟪v,RankExpander.incoming (arrows T) v⟫_ℂ).re := by
    rw [RankExpander.incoming,LinearMap.sum_apply,inner_sum,Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [Module.End.mul_apply,← LinearMap.adjoint_inner_left,inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [he,h.incoming,WithLp.prod_inner_apply,WithLp.prod_norm_sq_eq_of_L2]
  change (⟪v.fst,(0 : V)⟫_ℂ + ⟪v.snd,(b:ℂ) • v.snd⟫_ℂ).re ≤ _
  rw [inner_zero_right,zero_add,inner_smul_right,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    inner_self_eq_norm_sq_to_K]
  simp only [zero_mul,sub_zero]
  simp [← Complex.ofReal_pow]
  nlinarith [mul_nonneg hb (sq_nonneg ‖v.fst‖)]

end RankExpander
