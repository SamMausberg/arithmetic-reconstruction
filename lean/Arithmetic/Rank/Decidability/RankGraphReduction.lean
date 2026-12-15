import Arithmetic.Rank.Decidability.RankGraphShift

/-!
A uniform primitive recursive compilation with an integral shift
transfers the exact complexity of attainment and the lower bounds
for rationality and algebraicity of the value.
-/
namespace RankUniversal.Graphs
open RankGap.Graph922 Postfix
noncomputable section

structure Effective (K : Type*) [Field K] (φ : Instance → GraphInput) (b : Instance → ℕ) :
    Prop where
  primitive : Primrec φ
  shift : ∀ s, Shift (NCPoly.costs K (matrix s)) (ratios K (graph (φ s))) (b s)

def translate (φ : Instance → GraphInput) (e : ℕ) :=
  Encodable.encode (φ (Denumerable.ofNat Instance e))

def PropertyAt (K : Type*) [Field K] (P : ℝ → Prop) (e : ℕ) :=
  P (fractionalHaemers K (decoded e))

theorem shifted_rational {x : ℝ} (h : RationalValue x) (c : ℕ) :
    RationalValue (c+x) := by
  obtain ⟨a,d,hd,rfl⟩ := h
  refine ⟨c*d+a,d,hd,?_⟩
  rw [Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hd).ne']

theorem shifted_transcendental {x : ℝ} (h : Transcendental ℤ x) (c : ℕ) :
    Transcendental ℤ (c+x) := by
  intro ha
  exact h (by simpa only [add_sub_cancel_left] using ha.sub (isAlgebraic_nat c))

variable {K : Type*} [Field K] {φ : Instance → GraphInput} {b : Instance → ℕ}

namespace Effective
variable (h : Effective K φ b)
include h

theorem translate_prim : Primrec (translate φ) :=
  Primrec.encode.comp (h.primitive.comp (Primrec.ofNat Instance))

theorem reduces : Postfix.Problem K ≤₀ Graphs.Problem K := by
  refine ⟨translate φ,h.translate_prim.to_comp,fun n => ?_⟩
  rw [translate,Graphs.encoded_iff]
  exact (h.shift _).exists_least

theorem complete : CompleteTwo (Graphs.Problem K) :=
  ⟨Graphs.upper K,fun Q hQ => ((Postfix.complete K).2 Q hQ).trans h.reduces⟩

theorem glb (s : Instance) {x : ℝ} (hx : IsGLB (NCPoly.costs K (matrix s)) x) :
    fractionalHaemers K (graph (φ s)) = (b s:ℝ)+x := by
  have hm : ∃ v, v ∈ NCPoly.costs K (matrix s) := ⟨_,1,Nat.one_pos,0,rfl⟩
  obtain ⟨v,hv⟩ := hm
  obtain ⟨y,hy,_⟩ := (h.shift s).up v hv
  exact ((h.shift s).glb hx).csInf_eq ⟨y,hy⟩

theorem value (d : Box Unit) (e : ℕ) :
    fractionalHaemers K (decoded (translate φ (reduce d e))) =
      (b ((Block.objective d).instanceData e):ℝ) + (1-(d.closed e).slow.value) := by
  rw [decoded,translate,reduce,Denumerable.ofNat_encode,Denumerable.ofNat_encode]
  apply h.glb
  rw [reduce_costs]
  exact (d.closed e).slow.glb K

theorem property_hard {P : ℝ → Prop} (h₁ : ∀ x, RationalValue x → P x)
    (h₂ : ∀ x, P x → IsAlgebraic ℤ x) : HardTwo (Graphs.PropertyAt K P) := by
  obtain ⟨d,hd⟩ := Box.exists_universal
  have he : NonTotal ≤₀ Graphs.PropertyAt K P := by
    refine ⟨fun n => translate φ (reduce d n),
      (h.translate_prim.comp (reduce_prim d)).to_comp,fun n => ?_⟩
    rw [Graphs.PropertyAt,h.value]
    obtain ⟨hl,hy,hn⟩ := hd.dichotomy K n
    constructor
    · intro ha
      obtain ⟨x,hx⟩ := hy ha
      rw [hl.unique hx.isGLB]
      apply h₁
      apply shifted_rational
      obtain ⟨m,hm,X,hX⟩ := hx.1
      exact ⟨_,m,hm,hX⟩
    · intro hp
      by_contra ha
      exact shifted_transcendental (hn ha).1 _ (h₂ _ hp)
  exact fun _ hQ => (reduces_nonTotal hQ).trans he

theorem rationality_hard : HardTwo (Graphs.PropertyAt K RationalValue) :=
  h.property_hard (fun _ h => h) (fun _ h => h.algebraic)

theorem algebraicity_hard : HardTwo (Graphs.PropertyAt K (IsAlgebraic ℤ)) :=
  h.property_hard (fun _ h => h.algebraic) (fun _ h => h)

end Effective
end
end RankUniversal.Graphs
