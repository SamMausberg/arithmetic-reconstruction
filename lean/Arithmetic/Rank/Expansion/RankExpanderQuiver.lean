import Arithmetic.Rank.Expansion.RankExpanderArrows

/-!
A one-sided rank estimate for morphisms of a two-vertex quiver.
The approximation is measured only on the original arrows. The
corrected pair intertwines the arrows and their adjoints.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V W ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
variable [Fintype ι] {T : ι → V →ₗ[ℂ] W} {a b κ : ℝ}

lemma ArrowMass.split (h : ArrowMass T a b) (hb : 0 < b)
    {C : End ℂ (Pair V W)} (hc : Central (arrows T) C) :
    ∃ A : End ℂ V, ∃ B : End ℂ W, C = diag A B := by
  have hi : Commute C (RankExpander.incoming (arrows T)) := by
    have he : ∀ i, Commute C (arrows T i * (arrows T i).adjoint) :=
      fun i => (hc i).1.mul_right (hc i).2
    change C * RankExpander.incoming (arrows T) = RankExpander.incoming (arrows T) * C
    simp only [RankExpander.incoming,mul_sum,sum_mul,fun i => (he i).eq]
  have he (v : Pair V W) : C (pair (0 : V) v.snd) = pair (0 : V) (C v).snd := by
    have he := DFunLike.congr_fun hi.eq v
    rw [Module.End.mul_apply,Module.End.mul_apply,h.incoming,h.incoming,
      show pair (0:V) ((b:ℂ) • v.snd) = (b:ℂ) • pair (0:V) v.snd from
        Prod.ext (smul_zero _).symm rfl,
      show pair (0:V) ((b:ℂ) • (C v).snd) = (b:ℂ) • pair (0:V) (C v).snd from
        Prod.ext (smul_zero _).symm rfl,map_smul] at he
    exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr hb.ne')) he
  let A : End ℂ V := ((LinearMap.fst ℂ V W).comp C).comp (LinearMap.inl ℂ V W)
  let B : End ℂ W := ((LinearMap.snd ℂ V W).comp C).comp (LinearMap.inr ℂ V W)
  refine ⟨A,B,?_⟩
  apply LinearMap.ext
  intro v
  apply Prod.ext
  · have hv : pair v.fst (0:W) = v - pair (0:V) v.snd := by
      apply Prod.ext
      · change v.fst = v.fst - 0
        rw [sub_zero]
      · change (0:W) = v.snd - v.snd
        rw [sub_self]
    change (C v).fst = (C (pair v.fst (0:W))).fst
    rw [hv,map_sub,he]
    exact (sub_zero _).symm
  · have hh := congrArg (fun z : Pair V W => z.snd) (he v).symm
    exact hh

def arrowRange (T : ι → V →ₗ[ℂ] W) (A : End ℂ V) (B : End ℂ W) : Submodule ℂ W :=
  ⨆ i, LinearMap.range (B.comp (T i) - (T i).comp A)

theorem arrows_rank [Nonempty ι] (hm : ArrowMass T a b) (hb : 0 < b) (hk : 0 < κ)
    (hg : Gap (closedTuple (arrows T)) κ) (A : End ℂ V) (B : End ℂ W) :
    ∃ P : End ℂ V, ∃ Q : End ℂ W,
      (∀ i, Q.comp (T i) = (T i).comp P) ∧
      (∀ i, P.comp (T i).adjoint = (T i).adjoint.comp Q) ∧
      κ * Fintype.card ι * ((rk (A-P) : ℝ) + rk (B-Q)) ≤ b * finrank ℂ (arrowRange T A B) := by
  let J : W →ₗ[ℂ] Pair V W := LinearMap.inr ℂ V W
  let M := (arrowRange T A B).map J
  have hM : ∀ i x, diag A B (arrows T i x) - arrows T i (diag A B x) ∈ M := by
    intro i x
    have hh : B (T i x.fst) - T i (A x.fst) ∈ arrowRange T A B :=
      (le_iSup (fun j => LinearMap.range (B.comp (T j) - (T j).comp A)) i :
        LinearMap.range (B.comp (T i) - (T i).comp A) ≤ arrowRange T A B) ⟨_,rfl⟩
    refine ⟨_,hh,?_⟩
    apply Prod.ext
    · change (0:V) = A 0 - 0
      rw [map_zero,sub_zero]
    · rfl
  obtain ⟨C,hc,hR⟩ := directed_image (hm.row_bound hb.le) hb.le hk hg
    (hm.diag_commute A B) M hM
  obtain ⟨P,Q,rfl⟩ := hm.split hb hc
  refine ⟨P,Q,?_,?_,?_⟩
  · intro i
    apply LinearMap.ext
    intro x
    exact congrArg (fun z : Pair V W => z.snd)
      (DFunLike.congr_fun (hc i).1.eq (pair x (0:W)))
  · intro i
    apply LinearMap.ext
    intro y
    have he := DFunLike.congr_fun (hc i).2.eq (pair (0:V) y)
    rw [Module.End.mul_apply,Module.End.mul_apply,arrows,arrow_adj,arrow_adj] at he
    exact congrArg (fun z : Pair V W => z.fst) he
  · have hj : Function.Injective J := LinearMap.inr_injective
    have he : finrank ℂ M = finrank ℂ (arrowRange T A B) :=
      ((arrowRange T A B).equivMapOfInjective J hj).finrank_eq.symm
    rw [he,show diag A B - diag P Q = diag (A-P) (B-Q) from rfl,rk_diag,Nat.cast_add] at hR
    exact hR

end RankExpander
