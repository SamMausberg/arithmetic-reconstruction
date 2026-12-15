import Arithmetic.Rank.Decidability.RankSigmaComplete

/-!
The same code reduces non-totality to every property true on
nonnegative rational values and false on transcendental values.
No upper bound in the hierarchy for such properties is needed.
-/
namespace RankUniversal.Postfix
noncomputable section

def RationalValue (x : ℝ) := ∃ a d : ℕ, 0 < d ∧ x = (a:ℝ)/d

theorem RationalValue.algebraic {x : ℝ} (h : RationalValue x) : IsAlgebraic ℤ x := by
  obtain ⟨a,d,_,rfl⟩ := h
  rw [div_eq_mul_inv]
  exact (isAlgebraic_nat _).mul (isAlgebraic_nat _).inv

variable (K : Type*) [Field K] (P : ℝ → Prop)

def PropertyAt (n : ℕ) :=
  ∃ x, IsGLB (NCPoly.costs K (matrix (Denumerable.ofNat Instance n))) x ∧ P x

theorem value_reduction {b : Box Unit} (hb : b.Universal)
    (h₁ : ∀ x, RationalValue x → P x) (h₂ : ∀ x, P x → IsAlgebraic ℤ x) (n : ℕ) :
    PropertyAt K P (reduce b n) ↔ NonTotal n := by
  rw [PropertyAt,reduce,Denumerable.ofNat_encode,reduce_costs]
  obtain ⟨hl,hy,hn⟩ := hb.dichotomy K n
  constructor
  · rintro ⟨x,hx,h⟩
    by_contra h'
    have ha := h₂ x h
    rw [← hl.unique hx] at ha
    exact (hn h').1 ha
  · intro h
    obtain ⟨x,hx⟩ := hy h
    refine ⟨x,hx.isGLB,h₁ x ?_⟩
    obtain ⟨d,hd,X,hX⟩ := hx.1
    exact ⟨_,d,hd,hX⟩

def HardTwo (A : ℕ → Prop) := ∀ Q, SigmaTwo Q → Q ≤₀ A

theorem property_hard (h₁ : ∀ x, RationalValue x → P x)
    (h₂ : ∀ x, P x → IsAlgebraic ℤ x) : HardTwo (PropertyAt K P) := by
  obtain ⟨b,hb⟩ := Box.exists_universal
  intro Q hQ
  exact (reduces_nonTotal hQ).trans ⟨reduce b,(reduce_prim b).to_comp,
    fun n => (value_reduction K P hb h₁ h₂ n).symm⟩

theorem rationality_hard : HardTwo (PropertyAt K RationalValue) :=
  property_hard K _ (fun _ h => h) (fun _ h => h.algebraic)

theorem algebraicity_hard : HardTwo (PropertyAt K (IsAlgebraic ℤ)) :=
  property_hard K _ (fun _ h => h.algebraic) (fun _ h => h)

end
end RankUniversal.Postfix
