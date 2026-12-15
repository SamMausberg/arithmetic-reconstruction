import Arithmetic.Rank.Decidability.RankStrictPulse
import Arithmetic.Rank.Decidability.RankStrictUpper
import Arithmetic.Rank.Decidability.RankGraphGrowth

/-!
Exact matrix feasibility, strict comparison of fractional Haemers
values, and reaching fitting rank at most 3N are recursively enumerable
complete. A single primitive recursive reduction works over all fields,
with the promise that the last graph has value exactly three and
minimum ranks in {3N,3N+1}.
-/
universe u
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 Postfix Primrec
noncomputable section

variable (d : Box Unit)

def offset (e : ℕ) := Graphs.base ((Block.objective d).instanceData e)
def numerator (e : ℕ) := d.approximant (offset d) e (Search.cutoff e)
def denominator (e : ℕ) := 4^(Search.cutoff e)
def signal (e : ℕ) : Input := (familyGraph d e,numerator d e,denominator e)

theorem offset_prim : Primrec (offset d) :=
  base_prim.comp (Block.objective d).instance_prim

theorem numerator_prim : Primrec (numerator d) :=
  (d.approximant_prim (offset_prim d)).comp Primrec.id Search.cutoff_prim

theorem denominator_prim : Primrec denominator := Box.power_four.comp Search.cutoff_prim

theorem signal_prim : Primrec (signal d) :=
  (family_prim d).pair ((numerator_prim d).pair denominator_prim)

variable (K : Type*) [Field K]

theorem family_value (e : ℕ) :
    fractionalHaemers K (graph (familyGraph d e)) =
      (offset d e:ℝ)+(1-(d.closed e).slow.value) := by
  apply (effective K).glb
  rw [reduce_costs]
  exact (d.closed e).slow.glb K

theorem threshold (e : ℕ) :
    (numerator d e:ℝ)/denominator e =
      (offset d e:ℝ)+(1-(d.closed e).slow.reward (Search.cutoff e)) := by
  rw [numerator,denominator,Nat.cast_pow,Nat.cast_ofNat,d.approximation_eq]

variable {d}

theorem signal_iff (hd : d.DetectsHalt) (e : ℕ) :
    Below K (signal d e) ↔ Halt e := by
  have hp : 0 < (denominator e:ℝ) := by unfold denominator; positivity
  change (denominator e:ℝ)*fractionalHaemers K (graph (familyGraph d e)) <
    numerator d e ↔ _
  rw [← lt_div_iff₀' hp,threshold,family_value,←hd e]
  constructor <;> intro h <;> linarith only [h]

theorem below_complete : CompleteRE (Below K) := by
  obtain ⟨d,hd⟩ := Box.exists_detector
  exact CompleteRE.of_halt (below_re K)
    ⟨signal d,(signal_prim d).to_comp,fun e => (signal_iff K hd e).symm⟩

theorem equations_complete : CompleteRE (Postfix.Solvable K) :=
  ⟨Postfix.solvable_re K,fun _ hQ => ((below_complete K).2 _ hQ).trans
    ⟨equations,equations_prim.to_comp,below_equations K⟩⟩

theorem low_complete : CompleteRE (Low K) :=
  ⟨low_re K,fun _ hQ => ((below_complete K).2 _ hQ).trans
    ⟨three,three_prim.to_comp,below_three K⟩⟩

theorem promised :
    ∃ f : ℕ → GraphInput, Primrec f ∧ ∀ (K : Type u) [Field K], ∀ e,
      fractionalHaemers K (graph (f e)) = 3 ∧
      (fractionalHaemers K (graph (f e)) ∈ ratios K (graph (f e)) ↔ Halt e) ∧
      ∀ n, 0 < n → ∃ r, IsLeast (rankSet K (graph (f e)) n) r ∧
        (r = 3*n ∨ r = 3*n+1) := by
  obtain ⟨d,hd⟩ := Box.exists_detector
  refine ⟨fun e => three (signal d e),three_prim.comp (signal_prim d),?_⟩
  intro L _ e
  have hv := value_three L (signal d e)
  refine ⟨hv,?_,?_⟩
  · rw [←at_constant L hv,←below_three,signal_iff L hd]
  · intro n hn
    refine ⟨_,profile_three L (signal d e) hn,?_⟩
    split <;> simp

end
end RankUniversal.Graphs.Strict
