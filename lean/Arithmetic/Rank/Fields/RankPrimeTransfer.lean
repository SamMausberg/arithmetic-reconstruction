import Arithmetic.Rank.Fields.RankPrimeGap
import Arithmetic.Rank.Fields.RankPrimePolynomial
import Arithmetic.Rank.Decidability.RankGraphReduction
import Arithmetic.Rank.Profiles.RootInfimum

/-!
The schedule and the graph do not depend on the characteristic. At each
prime (and at zero) the witnessing ordinary machine determines the value.
For sparse outputs we get a rational/Liouville dichotomy.
-/
namespace RankUniversal.Calendar
open RankGap.Graph922 Postfix Machine
noncomputable section

theorem liouville_shift (b : ℕ) {x : ℝ} (h : Liouville x) :
    Liouville (b + (1-x)) := by
  intro n
  obtain ⟨a,d,hd,hx,he⟩ := h n
  have hne : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  refine ⟨((b:ℤ)+1)*d-a,d,hd,?_⟩
  have hu : ((((b:ℤ)+1)*d-a:ℤ):ℝ)/d = b+(1-(a:ℝ)/d) := by
    push_cast
    rw [sub_div,mul_div_cancel_right₀ _ hne]
    ring
  rw [hu]
  constructor
  · exact fun hh => hx (by linarith only [hh])
  · rwa [show (b:ℝ)+(1-x) - (b+(1-(a:ℝ)/d)) = -(x-(a:ℝ)/d) by ring,abs_neg]

structure Profile (K : Type*) [Field K] {V : Type*} [Fintype V] (G : SimpleGraph V) (x : ℝ) (H : Prop) : Prop where
  value : fractionalHaemers K G = x
  attained : x ∈ ratios K G ↔ H
  rational : RationalValue x ↔ H
  algebraic : IsAlgebraic ℤ x ↔ H
  exceptional : Liouville x ↔ ¬ H

variable {ι κ : Type*} [Fintype ι] (p : Schedule ι)

abbrev matrix := Polynomial.objective p
abbrev graph := NCPoly.Graph.graph (matrix p)
def offset := NCPoly.Graph.base (matrix p)

theorem transfer {m : ℕ} {q : Machine κ} {f : ι → κ} (r : p.Tracks m q f)
    (K : Type*) [Field K] [CharP K m] {H : Prop} (hq : q.Quiet ↔ H) (hs : q.Sparse) :
    Profile K (graph p) (offset p + (1-q.value)) H := by
  have hl := (Polynomial.profile p r K _).mpr q.value_lub
  have hv := NCPoly.Graph.value _ _ hl
  change fractionalHaemers K (graph p) = offset p + (1-q.value) at hv
  have h₁ (h : H) : offset p + (1-q.value) ∈ ratios K (graph p) := by
    obtain ⟨k,hk⟩ := hq.mpr h
    have hm := Polynomial.attained_if_stops p r K k hk
    rw [← hv]
    apply (NCPoly.Graph.attained _ _ hl).mpr
    rw [hl.unique hm.isGLB]
    exact hm.1
  have h₂ (h : offset p + (1-q.value) ∈ ratios K (graph p)) :
      RationalValue (offset p + (1-q.value)) := by
    obtain ⟨n,hn,a,_,he⟩ := h
    exact ⟨a,n,hn,he⟩
  have h₃ (h : ¬ H) : Liouville (offset p + (1-q.value)) :=
    liouville_shift _ (q.value_liouville hs (mt hq.mp h))
  have h₄ (h : IsAlgebraic ℤ ((offset p:ℝ) + (1-q.value))) : H :=
    Classical.byContradiction (fun h' => (h₃ h').transcendental h)
  exact ⟨hv,⟨fun h => h₄ (h₂ h).algebraic,h₁⟩,⟨fun h => h₄ h.algebraic,h₂ ∘ h₁⟩,
    ⟨h₄,fun h => (h₂ (h₁ h)).algebraic⟩,
    ⟨fun h h' => h.transcendental (h₂ (h₁ h')).algebraic,h₃⟩⟩

end
end RankUniversal.Calendar
