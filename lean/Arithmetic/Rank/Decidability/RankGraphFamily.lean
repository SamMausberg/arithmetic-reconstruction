import Arithmetic.Rank.Decidability.RankGraphReduction
import Arithmetic.Rank.Decidability.RankSigmaApproximation

/-!
The same coded graph family, independent of the field, admits uniformly
primitive-recursive approximations and has three exact recognition
problems complete at the second level.
-/
universe u
namespace RankUniversal.Graphs
open Postfix RankGap.Graph922
noncomputable section

def UniformFamily (K : Type*) [Field K] (c : ℕ → ℕ) (f : ℕ → ℕ → ℕ) :=
  Approximates f (fun n => fractionalHaemers K (decoded (c n))) ∧
    CompleteTwo (fun n => Graphs.Problem K (c n)) ∧
    ∀ P : ℝ → Prop, (∀ x, RationalValue x → P x) →
      (∀ x, P x → IsAlgebraic ℤ x) →
      CompleteTwo (fun n => Graphs.PropertyAt K P (c n))

namespace Effective
variable {K : Type*} [Field K] {φ : Instance → GraphInput} {b : Instance → ℕ}
    (h : Effective K φ b) {d : Box Unit}
include h

theorem family (hd : d.Universal) :
    UniformFamily K (fun n => translate φ (reduce d n))
      (d.approximant (fun n => b ((Block.objective d).instanceData n))) := by
  refine ⟨?_,?_,?_⟩
  · simp only [h.value]
    exact d.approximation _
  · have he : (fun n => Graphs.Problem K (translate φ (reduce d n))) = NonTotal := by
      funext n
      apply propext
      rw [translate,Graphs.encoded_iff,←(h.shift _).exists_least]
      exact (reduce_iff d K n).trans (hd.attainment_iff K n)
    rw [he]
    exact nonTotal_complete
  · intro P h₁ h₂
    have he : (fun n => Graphs.PropertyAt K P (translate φ (reduce d n))) = NonTotal := by
      funext n
      apply propext
      rw [Graphs.PropertyAt,h.value]
      obtain ⟨hl,hy,hn⟩ := hd.dichotomy K n
      constructor
      · intro hp
        by_contra ha
        exact shifted_transcendental (hn ha).1 _ (h₂ _ hp)
      · intro ha
        obtain ⟨x,hx⟩ := hy ha
        rw [hl.unique hx.isGLB]
        apply h₁
        apply shifted_rational
        obtain ⟨m,hm,X,hX⟩ := hx.1
        exact ⟨_,m,hm,hX⟩
    rw [he]
    exact nonTotal_complete

end Effective

theorem exists_uniform {φ : Instance → GraphInput} {b : Instance → ℕ} (hb : Primrec b)
    (h : ∀ (K : Type u) [Field K], Effective K φ b) (hφ : Primrec φ) :
    ∃ c f, Primrec c ∧ Primrec₂ f ∧ ∀ (K : Type u) [Field K], UniformFamily K c f := by
  obtain ⟨d,hd⟩ := Box.exists_universal
  refine ⟨fun n => translate φ (reduce d n),
    d.approximant (fun n => b ((Block.objective d).instanceData n)),?_,?_,?_⟩
  · exact (Primrec.encode.comp (hφ.comp (Primrec.ofNat Instance))).comp (reduce_prim d)
  · exact d.approximant_prim (hb.comp (Block.objective d).instance_prim)
  · exact fun K _ => (h K).family hd

end
end RankUniversal.Graphs
