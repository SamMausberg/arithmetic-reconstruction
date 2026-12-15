import Arithmetic.Rank.Decidability.RankGraphMatrix

/-!
Σ²₀ membership for finite attainment of the fractional Haemers bound.
Input graphs are coded by a vertex count and a list of prohibited pairs.
-/
namespace RankUniversal

theorem SigmaTwo.precompose {P : ℕ → Prop} (h : SigmaTwo P) {f : ℕ → ℕ} (hf : Computable f) :
    SigmaTwo (fun n => P (f n)) := by
  obtain ⟨R,hR,he⟩ := h
  exact ⟨fun z => R ((f z.1.1,z.1.2),z.2),
    ComputablePred.computable_of_manyOneReducible
      ⟨fun z => ((f z.1.1,z.1.2),z.2),((hf.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.fst)).pair Computable.snd,fun _ => Iff.rfl⟩ hR,
      fun n => he _⟩

namespace Graphs
open RankGap.Graph922
open Primrec

theorem membership_prim {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {x : α → β} (hl : Primrec l) (hx : Primrec x) :
    PrimrecPred (fun a => x a ∈ l a) :=
  (Primrec.eq.exists_mem_list.comp hl hx).of_eq (fun _ => by simp)

theorem instruction_prim {α : Type*} [Primcodable α] {s : α → GraphInput} {i j : α → ℕ}
    (hs : Primrec s) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => instruction (s z) (i z) (j z)) := by
  have h₁ := membership_prim (snd.comp hs) (hi.pair hj)
  have h₂ := membership_prim (snd.comp hs) (hj.pair hi)
  exact Primrec.ite (Primrec.eq.comp hi hj) (const [(1,1)]) (Primrec.ite (h₁.or h₂)
    (const [(1,0)]) (list_cons.comp ((const 0).pair (Primrec₂.natPair.comp hi hj)) (const [])))

theorem instance_prim : Primrec instanceCode :=
  (Primrec₂.natPair.comp fst fst).pair (fst.pair (fst.pair
    (list_map (list_range.comp fst) (Primrec₂.mk
      (list_map (list_range.comp (fst.comp fst))
        (Primrec₂.mk (instruction_prim (fst.comp fst) (snd.comp fst) snd)))))))

variable (K : Type*) [Field K]

def decoded (e : ℕ) := graph (Denumerable.ofNat GraphInput e)

def Problem (e : ℕ) := ∃ x, IsLeast (ratios K (decoded e)) x

theorem encoded_iff (s : GraphInput) :
    Problem K (Encodable.encode s) ↔ ∃ x, IsLeast (ratios K (graph s)) x := by
  rw [Problem,decoded,Denumerable.ofNat_encode]

theorem attainment (e : ℕ) :
    Problem K e ↔ fractionalHaemers K (decoded e) ∈ ratios K (decoded e) := by
  constructor
  · rintro ⟨x,hx⟩
    rw [fractionalHaemers,hx.isGLB.csInf_eq ⟨x,hx.1⟩]
    exact hx.1
  · intro h
    refine ⟨_,h,?_⟩
    have hb : BddBelow (ratios K (decoded e)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨n,hn,r,_,rfl⟩
      positivity
    exact fun _ hy => csInf_le hb hy

def polynomialCode (e : ℕ) :=
  Encodable.encode (instanceCode (Denumerable.ofNat GraphInput e))

theorem polynomial_prim : Primrec polynomialCode :=
  Primrec.encode.comp (instance_prim.comp (Primrec.ofNat GraphInput))

theorem polynomial_iff (e : ℕ) :
    Postfix.Problem K (polynomialCode e) ↔ Problem K e := by
  rw [polynomialCode,Postfix.encoded_iff]
  unfold Attains
  rw [instance_costs]
  rfl

theorem upper : SigmaTwo (Problem K) := by
  have he : (fun n => Postfix.Problem K (polynomialCode n)) = Problem K :=
    funext (fun n => propext (polynomial_iff K n))
  rw [←he]
  exact (Postfix.upper K).precompose polynomial_prim.to_comp

end Graphs
end RankUniversal
