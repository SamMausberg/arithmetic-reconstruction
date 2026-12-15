import Arithmetic.Rank.Operators.RankChannelTransfer

/-!
The constructed linear maps have nonnegative rational coefficients,
even though their optimal amplified rank ratios need not be algebraic.
-/
namespace RankChannel
open RankLinear
open scoped Matrix ComplexOrder
noncomputable section
variable {I J K L : Type*}

def Whole (X : Mat I) := ∀ i j, ∃ n : ℕ, X i j = (n:ℂ)
def Preserves (G : Op I J) := ∀ X, Whole X → Whole (G X)

def Rational (G : Op I J) :=
  ∃ d : ℕ, 0 < d ∧ ∀ X, Whole X → ∀ i j, ∃ n : ℕ, G X i j = (n:ℂ)/d

theorem Preserves.add {F G : Op I J} (hf : Preserves F) (hg : Preserves G) :
    Preserves (F+G) := by
  intro X h i j
  obtain ⟨a,ha⟩ := hf X h i j
  obtain ⟨b,hb⟩ := hg X h i j
  exact ⟨a+b,by rw [LinearMap.add_apply,Matrix.add_apply,ha,hb,Nat.cast_add]⟩

theorem preserves_sum [Fintype K] {F : K → Op I J} (h : ∀ k, Preserves (F k)) :
    Preserves (∑ k, F k) := by
  intro X hx i j
  choose a ha using fun k => h k X hx i j
  exact ⟨∑ k, a k,by simp [LinearMap.sum_apply,Matrix.sum_apply,ha]⟩

theorem Preserves.comp {F : Op I J} {G : Op J L}
    (hg : Preserves G) (hf : Preserves F) : Preserves (G.comp F) :=
  fun X h => hg _ (hf X h)

theorem preserves_wire (f : J → Option I) : Preserves (wire f) := by
  intro X h i j
  change ∃ n : ℕ, cut X f f i j = (n:ℂ)
  cases hi : f i <;> cases hj : f j <;> simp [cut,hi,hj] <;>
    first | exact ⟨0,Nat.cast_zero.symm⟩ | exact h _ _

theorem preserves_direct {F : Op I J} {G : Op I K} (hf : Preserves F)
    (hg : Preserves G) : Preserves (direct F G) :=
  ((preserves_wire _).comp hf).add ((preserves_wire _).comp hg)

theorem preserves_dephase (I : Type*) : Preserves (dephase I) :=
  preserves_direct (preserves_wire _) (preserves_wire _)

theorem rational [Fintype J] (F : Selector I J) (t : ℕ) : Rational (make F t) := by
  have hc : Preserves (core F) := preserves_sum (fun _ => preserves_wire _)
  have hr : Preserves (reserve F) :=
    (preserves_sum (fun _ => preserves_wire _)).comp (preserves_dephase _)
  have hp : Preserves (copies (Two I) (count J t)) := preserves_sum (fun _ => preserves_wire _)
  have h := preserves_direct (preserves_direct hc hr) (hp.comp (preserves_dephase _))
  refine ⟨degree J t,degree_pos J t,?_⟩
  intro X hx i j
  obtain ⟨n,hn⟩ := h X hx i j
  exact ⟨n,by rw [make,LinearMap.smul_apply,Matrix.smul_apply,hn,smul_eq_mul,coeff,
    div_eq_mul_inv,mul_comm]⟩

end
end RankChannel
