import Arithmetic.Rank.Operators.RankChannelRational
import Arithmetic.Rank.Operators.RankLinearPrime
import Arithmetic.Rank.Algebraic.RankAlgebraicGraph

/-!
The amplified lower rank ratio of one rational quantum channel can
be a Liouville number, even under the equal-marginal restriction.
Every nonnegative algebraic real occurs up to integer translation.
-/
namespace RankChannel
open RankLinear RankUniversal RankGap.Graph922
open scoped Matrix ComplexOrder
noncomputable section
variable {I J α : Type*} [Fintype I] [Fintype J] [Fintype α]

def Between (F : Op I J) (A : ℕ → Set ℝ) : Prop :=
  ∀ N, physical F N ⊆ A N ∧ A N ⊆ raw F N

theorem physical_between (F : Op I J) : Between F (physical F) :=
  fun N => ⟨Set.Subset.rfl,physical_raw F N⟩

theorem raw_between (F : Op I J) : Between F (raw F) :=
  fun N => ⟨physical_raw F N,Set.Subset.rfl⟩

theorem all (G : SimpleGraph α) : Rational (transfer G) ∧ Channel (transfer G) ∧
    ∀ A, Between (transfer G) A → Realizes ℂ G A :=
  ⟨rational _ _,(main G).1,fun _ h =>
    realizes _ (builds ℂ G) le_rfl (fun n => (h n).1) (fun n => (h n).2)⟩

theorem liouville :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (F : Op I J) (x : ℝ),
      Rational F ∧ Channel F ∧ Liouville x ∧
      ∀ A, Between F A → delta A = x ∧ x ∉ allLevels A ∧
        ∀ N, 0 < N → ∃ y, IsLeast (A N) y ∧ x < y := by
  obtain ⟨s,_,_,hs⟩ := Calendar.realize.{0} nonTotal_sigma
  let G := Graphs.graph s
  obtain ⟨hr,hc,he⟩ := all G
  let x := (cost (Fin s.1):ℝ) + fractionalHaemers ℂ G
  have h0 := he _ (raw_between _)
  have hl : Liouville x := by
    rw [show x = _ from h0.value.symm]
    exact (h0.signal (hs.at_zero ℂ)).exceptional.mpr (not_false)
  refine ⟨_,_,inferInstance,inferInstance,transfer G,x,hr,hc,hl,?_⟩
  intro A hA
  have h := he A hA
  have ha : x ∉ allLevels A := by
    rw [show x = _ from h.value.symm,(h.signal (hs.at_zero ℂ)).attained]
    exact not_false
  refine ⟨h.value,ha,?_⟩
  intro N hn
  obtain ⟨d,_,_,hy,_⟩ := h.least_level hn
  exact ⟨_,hy,lt_of_le_of_ne (h.glb.1 ⟨N,hn,hy.1⟩)
    (fun e => ha ⟨N,hn,e.symm ▸ hy.1⟩)⟩

theorem algebraic {x : ℝ} (ha : IsAlgebraic ℤ x) (hx : 0 ≤ x) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (F : Op I J) (b : ℕ),
      Rational F ∧ Channel F ∧ ∀ A, Between F A → delta A = (b:ℝ) + x := by
  obtain ⟨V,hV,G,b,hb⟩ := RankAlgebraic.graph_algebraic.{0} ha hx
  obtain ⟨hr,hc,he⟩ := all G
  refine ⟨_,_,inferInstance,inferInstance,transfer G,cost V + b,hr,hc,?_⟩
  intro A hA
  rw [(he _ hA).value,hb ℂ,Nat.cast_add,add_assoc]

end
end RankChannel
