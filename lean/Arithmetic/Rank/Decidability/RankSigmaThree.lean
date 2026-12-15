import Arithmetic.Rank.Decidability.RankSigmaValues

/-!
Third-level recognition of root properties of rank infima. A continuous
function vanishes at an infimum exactly when arbitrarily small residuals
occur below every certified upper bound. This uses only one universal
quantifier followed by one existential quantifier.
-/
namespace RankUniversal
open Primrec Encodable Denumerable
noncomputable section

def SigmaThree (P : ℕ → Prop) :=
  ∃ R : ((ℕ × ℕ) × ℕ) × ℕ → Prop, ComputablePred R ∧
    ∀ e, P e ↔ ∃ a, ∀ t, ∃ v, R (((e,a),t),v)

theorem SigmaThree.precompose {P : ℕ → Prop} (h : SigmaThree P) {f : ℕ → ℕ} (hf : Primrec f) :
    SigmaThree (fun n => P (f n)) := by
  obtain ⟨R,hR,he⟩ := h
  exact ⟨fun z => R (((f z.1.1.1,z.1.1.2),z.1.2),z.2),
    ComputablePred.computable_of_manyOneReducible
      ⟨fun z => (((f z.1.1.1,z.1.1.2),z.1.2),z.2),
        ((((hf.comp (fst.comp (fst.comp fst))).pair (snd.comp (fst.comp fst))).pair
          (snd.comp fst)).pair snd).to_comp,fun _ => Iff.rfl⟩ hR,
      fun n => he _⟩

theorem SigmaThree.of_prim {A B C : Type*} [Denumerable A] [Denumerable B] [Denumerable C]
    {Q : ℕ → Prop} {R : ((ℕ × A) × B) × C → Prop}
    (hR : PrimrecPred R) (h : ∀ n, Q n ↔ ∃ a, ∀ u, ∃ v, R (((n,a),u),v)) :
    SigmaThree Q := by
  refine ⟨fun z => R (((z.1.1.1,ofNat A z.1.1.2),ofNat B z.1.2),ofNat C z.2),?_,?_⟩
  · exact (hR.comp ((((fst.comp (fst.comp fst)).pair
      ((Primrec.ofNat A).comp (snd.comp (fst.comp fst)))).pair
        ((Primrec.ofNat B).comp (snd.comp fst))).pair ((Primrec.ofNat C).comp snd))).computablePred
  · intro e
    rw [h e]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨encode a,fun n => ?_⟩
      obtain ⟨v,hv⟩ := ha (ofNat B n)
      exact ⟨encode v,by simpa only [ofNat_encode] using hv⟩
    · rintro ⟨a,ha⟩
      refine ⟨ofNat A a,fun u => ?_⟩
      obtain ⟨v,hv⟩ := ha (encode u)
      exact ⟨ofNat C v,by simpa only [ofNat_encode] using hv⟩

theorem root_at_glb {S : Set ℝ} {x : ℝ} (h : IsGLB S x) {f : ℝ → ℝ} (hf : Continuous f) :
    f x = 0 ↔ ∀ k : ℕ, ∀ a ∈ S, ∃ y ∈ S, y ≤ a ∧ |f y| < 1/(k+1:ℝ) := by
  constructor
  · intro he k a ha
    have hp : 0 < 1/(k+1:ℝ) := by positivity
    rcases (h.1 ha).eq_or_lt with rfl|hl
    · exact ⟨_,ha,le_rfl,by simpa [he] using hp⟩
    obtain ⟨δ,hδ,hd⟩ := (Metric.continuousAt_iff (a := x)).mp hf.continuousAt _ hp
    obtain ⟨y,hy,h₁,h₂⟩ := h.exists_between (lt_min hl (lt_add_of_pos_right _ hδ))
    have hd' := hd (x := y) (by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith only [h₂.trans_le (min_le_right _ _)])
    exact ⟨y,hy,(h₂.trans_le (min_le_left _ _)).le,by simpa [Real.dist_eq,he] using hd'⟩
  · intro ht
    by_contra hn
    have hε : 0 < |f x|/2 := by positivity
    obtain ⟨δ,hδ,hd⟩ := (Metric.continuousAt_iff (a := x)).mp hf.continuousAt _ hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨a,ha,_,ha'⟩ := h.exists_between (lt_add_of_pos_right _ hδ)
    obtain ⟨y,hy,h₁,h₂⟩ := ht k a ha
    have hd' := hd (x := y) (by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (h.1 hy))]
      linarith only [h₁,ha'])
    have ht' := dist_triangle (f x) (f y) 0
    rw [dist_comm (f x) (f y),Real.dist_eq _ 0,Real.dist_eq _ 0,sub_zero,sub_zero] at ht'
    linarith only [hd',ht',h₂,hk]

namespace Postfix
open NCPoly Coeff
variable (K : Type*) [Field K] (s : Instance)

theorem certificate_lower :
    lowerBounds (NCPoly.costs K (matrix s)) = lowerBounds (certificates (ringChar K) s) := by
  ext x
  constructor
  · intro h y hy
    obtain ⟨a,ha,h₁⟩ := certificate_cost K s hy
    obtain ⟨b,hb,h₂⟩ := extension_upper (matrix s) (algebraMap (prime K) K) ha
    exact ((h hb).trans h₂).trans h₁
  · intro h y hy
    obtain ⟨a,ha,h₁⟩ := extension_lower (matrix s) (prime K) hy
    exact (h (encode_cost K s ha)).trans h₁

theorem certificate_glb (x : ℝ) :
    IsGLB (NCPoly.costs K (matrix s)) x ↔ IsGLB (certificates (ringChar K) s) x := by
  unfold IsGLB
  rw [certificate_lower]

theorem glb_exists : ∃ x, IsGLB (NCPoly.costs K (matrix s)) x := by
  refine ⟨_,isGLB_csInf ⟨_,1,Nat.one_pos,0,rfl⟩ ⟨0,?_⟩⟩
  rintro _ ⟨n,hn,X,rfl⟩
  positivity

end Postfix
end
end RankUniversal
