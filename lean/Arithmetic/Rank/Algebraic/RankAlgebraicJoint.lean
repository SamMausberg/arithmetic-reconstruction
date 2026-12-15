import Arithmetic.Rank.Algebraic.RankAlgebraicPolynomial
import Arithmetic.Rank.Algebraic.RankAlgebraicSynthesis

/-!
Main simultaneous realization theorem for an arbitrary finite partition
of one by positive real algebraic weights. The output for any union of
parts is a sum of coordinate projections in a common set of witnesses.
-/
namespace RankAlgebraic
open NCPoly
noncomputable section
open scoped Classical

variable {G ι τ : Type} [Fintype G] [Fintype τ] (g : G → ℝ)

def expandSet (ι : Type) [Fintype ι] (H : Finset G) : Finset (G × ι) :=
  Finset.univ.filter (fun p => p.1 ∈ H)

theorem expanded_weight [Fintype ι] (S : Recurrence (G × ι))
    (hs : ∀ h, ∑ i, S.v (h,i) = g h) (H : Finset G) :
    S.weight (expandSet ι H) = ∑ h ∈ H, g h := by
  rw [Recurrence.weight,expandSet,Finset.sum_filter,Fintype.sum_prod_type]
  have he (h : G) : ∑ i, (if h ∈ H then S.v (h,i) else 0) =
      if h ∈ H then g h else 0 := by
    by_cases h' : h ∈ H <;> simp [h',hs]
  simp only [he]
  simp

def Joint (K : Type*) [Field K] (f : τ → Expr ι) (c : ℕ) (p : Finset G → Expr ι) :=
  (∀ H, Stable K f c (p H) (∑ h ∈ H, g h)) ∧
  (∀ k : ℕ, ∃ n > k, ∃ X : ι → Matrix (Fin n) (Fin n) K,
    defect f X ≤ Fintype.card τ ∧ (∀ r, PartialMatrix (X r)) ∧
    ∃ θ : Fin n → G, ∀ H, Projects (eval X (p H)) θ H) ∧
  (∀ H, IsGLB (NCPoly.costs K (charge f c (p H))) (∑ h ∈ H, g h))

theorem joint_of_recurrence [Nonempty G] [Fintype ι] [Nonempty ι]
    (S : Recurrence (G × ι)) (hs : ∀ h, ∑ i, S.v (h,i) = g h) (K : Type*) [Field K] :
    Joint g K S.rel S.penalty (fun H => S.output (expandSet ι H)) := by
  refine ⟨fun H => ?_,fun k => ?_,fun H => ?_⟩
  · rw [← expanded_weight g S hs H]
    exact S.stable K _
  · obtain ⟨n,hn,X,hX,hp,θ,hθ⟩ := S.witness K k
    refine ⟨n,hn,X,hX,hp,fun i => (θ i).1,fun H j => ?_⟩
    simpa [expandSet] using hθ (expandSet ι H) j
  · rw [← expanded_weight g S hs H]
    exact S.glb K _

theorem simultaneous [Nonempty G] (ha : ∀ h, IsAlgebraic ℤ (g h))
    (hp : ∀ h, 0 < g h) (hs : ∑ h, g h = 1) :
    ∃ (I T : Type) (_ : Fintype I) (_ : Fintype T)
      (f : T → Expr I) (c : ℕ) (p : Finset G → Expr I),
      ∀ (K : Type*) [Field K], Joint g K f c p := by
  obtain ⟨n,hn,S,h⟩ := synthesis g ha hp hs
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact ⟨S.Letter,S.Test,inferInstance,inferInstance,_,_,_,fun K _ =>
    joint_of_recurrence g S h K⟩

theorem realize {x : ℝ} (ha : IsAlgebraic ℤ x) (h₀ : 0 < x) (h₁ : x < 1) :
    ∃ (I T : Type) (_ : Fintype I) (_ : Fintype T) (f : T → Expr I),
      ∀ (K : Type*) [Field K], IsGLB (NCPoly.costs K (diagonal f)) x := by
  let g : Bool → ℝ := fun j => if j then x else 1-x
  have hg : ∀ j, IsAlgebraic ℤ (g j) := by
    intro j
    cases j
    · exact isAlgebraic_one.sub ha
    · exact ha
  have hp : ∀ j, 0 < g j := by
    intro j
    cases j
    · exact sub_pos.mpr h₁
    · exact h₀
  have hs : ∑ j, g j = 1 := by simp [g]
  obtain ⟨I,T,hI,hT,f,c,p,h⟩ := simultaneous g hg hp hs
  refine ⟨I,Unit ⊕ Fin c × T,hI,inferInstance,
    Sum.elim (fun _ => p {true}) (fun t => f t.2),fun K _ => ?_⟩
  simpa only [charge,Finset.sum_singleton] using (h K).2.2 {true}

end
end RankAlgebraic
