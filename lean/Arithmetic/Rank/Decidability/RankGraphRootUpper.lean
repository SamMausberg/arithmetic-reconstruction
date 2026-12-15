import Arithmetic.Rank.Decidability.RankGraphReduction
import Arithmetic.Rank.Decidability.RankSigmaRootUpper

/-!
The same Σ³₀ upper bounds hold for rationality and algebraicity of
fractional Haemers values on all coded finite graphs.
-/
namespace RankUniversal.Graphs
open Postfix RankGap.Graph922
noncomputable section

variable (K : Type*) [Field K]

theorem value_property (P : ℝ → Prop) (e : ℕ) :
    Postfix.PropertyAt K P (polynomialCode e) ↔ Graphs.PropertyAt K P e := by
  let s := Denumerable.ofNat GraphInput e
  obtain ⟨x,hx⟩ := glb_exists K (instanceCode s)
  have hn : (NCPoly.costs K (matrix (instanceCode s))).Nonempty :=
    ⟨_,1,Nat.one_pos,0,rfl⟩
  have hv : fractionalHaemers K (decoded e) = x := by
    change sInf (ratios K (graph s)) = x
    rw [←instance_costs]
    exact hx.csInf_eq hn
  rw [Postfix.PropertyAt,polynomialCode,Denumerable.ofNat_encode,Graphs.PropertyAt,hv]
  constructor
  · rintro ⟨y,hy,h⟩
    rwa [hx.unique hy]
  · exact fun h => ⟨x,hx,h⟩

theorem value_upper {P : ℝ → Prop} (h : SigmaThree (Postfix.PropertyAt K P)) :
    SigmaThree (Graphs.PropertyAt K P) := by
  have he : (fun n => Postfix.PropertyAt K P (polynomialCode n)) = Graphs.PropertyAt K P :=
    funext (fun n => propext (value_property K P n))
  rw [←he]
  exact h.precompose polynomial_prim

theorem rationality_upper : SigmaThree (Graphs.PropertyAt K RationalValue) :=
  value_upper K (Postfix.rationality_upper K)

theorem algebraicity_upper : SigmaThree (Graphs.PropertyAt K (IsAlgebraic ℤ)) :=
  value_upper K (Postfix.algebraicity_upper K)

end
end RankUniversal.Graphs
