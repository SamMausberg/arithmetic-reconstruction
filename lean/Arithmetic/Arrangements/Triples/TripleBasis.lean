import Arithmetic.Arrangements.Triples.TripleDefect
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic.Tauto

/-!
A simultaneous basis for a distributive triple. Choose new vectors for
the common intersection, the three pair intersections, the individual
subspaces and an ambient complement. Counting dimensions shows that
the resulting spanning set is a basis.
-/
noncomputable section
namespace TripleDefect
open Module Submodule

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem layer (A B : Submodule K V) (h : A ≤ B) :
    ∃ s : Finset V, A ⊔ span K (s : Set V) = B ∧ s.card + finrank K A = finrank K B := by
  obtain ⟨C,hc⟩ := A.exists_isCompl
  have j : A ⊔ (C ⊓ B) = B := by rw [← sup_inf_assoc_of_le C h,hc.sup_eq_top,top_inf_eq]
  have m : A ⊓ (C ⊓ B) = ⊥ := by rw [← inf_assoc,hc.inf_eq_bot,bot_inf_eq]
  have eq := finrank_sup_add_finrank_inf_eq A (C ⊓ B)
  rw [j,m,finrank_bot] at eq
  obtain ⟨s,_,hs,ht,_⟩ := exists_finset_span_eq_linearIndepOn K
    (↑(C ⊓ B : Submodule K V) : Set V)
  rw [span_eq] at hs ht
  exact ⟨s,by rw [ht,j],by omega⟩

set_option maxHeartbeats 600000 in
/-- A basis adapted to each label, with no restrictions on the ambient sum. -/
theorem simultaneous_set (Y : Triple K V) (h : Kills Y Y) :
    ∃ s : Finset V, span K (s : Set V) = ⊤ ∧ s.card = finrank K V ∧
      (∃ u : Finset V, u ⊆ s ∧ span K (u : Set V) = Y.A) ∧
      (∃ u : Finset V, u ⊆ s ∧ span K (u : Set V) = Y.B) ∧
      (∃ u : Finset V, u ⊆ s ∧ span K (u : Set V) = Y.C) := by
  classical
  let T := Y.A ⊓ Y.B ⊓ Y.C
  let AB := Y.A ⊓ Y.B
  let AC := Y.A ⊓ Y.C
  let BC := Y.B ⊓ Y.C
  let S := Y.A ⊔ (Y.B ⊔ Y.C)
  obtain ⟨t,ht,ct⟩ := layer (⊥ : Submodule K V) T bot_le
  rw [bot_sup_eq] at ht
  rw [finrank_bot] at ct
  obtain ⟨ab,hab,cab⟩ := layer T AB (by unfold T AB; order)
  obtain ⟨ac,hac,cac⟩ := layer T AC (by unfold T AC; order)
  obtain ⟨bc,hbc,cbc⟩ := layer T BC (by unfold T BC; order)
  obtain ⟨a,ha,ca⟩ := layer (AB ⊔ AC) Y.A (by unfold AB AC; order)
  obtain ⟨b,hb,cb⟩ := layer (AB ⊔ BC) Y.B (by unfold AB BC; order)
  obtain ⟨c,hc,cc⟩ := layer (AC ⊔ BC) Y.C (by unfold AC BC; order)
  obtain ⟨d,hd,cd⟩ := layer S ⊤ le_top
  rw [finrank_top] at cd
  let sa := (t ∪ ab) ∪ (t ∪ ac) ∪ a
  let sb := (t ∪ ab) ∪ (t ∪ bc) ∪ b
  let sc := (t ∪ ac) ∪ (t ∪ bc) ∪ c
  have ea : span K (sa : Set V) = Y.A := by
    simp only [sa,Finset.coe_union,span_union,ht,hab,hac,ha]
  have eb : span K (sb : Set V) = Y.B := by
    simp only [sb,Finset.coe_union,span_union,ht,hab,hbc,hb]
  have ec : span K (sc : Set V) = Y.C := by
    simp only [sc,Finset.coe_union,span_union,ht,hac,hbc,hc]
  let s := sa ∪ (sb ∪ sc) ∪ d
  have es : span K (s : Set V) = ⊤ := by
    simpa only [s,Finset.coe_union,span_union,ea,eb,ec,S] using hd
  have ea' := finrank_sup_add_finrank_inf_eq AB AC
  have eb' := finrank_sup_add_finrank_inf_eq AB BC
  have ec' := finrank_sup_add_finrank_inf_eq AC BC
  rw [show AB ⊓ AC = T by unfold AB AC T; order] at ea'
  rw [show AB ⊓ BC = T by unfold AB BC T; order] at eb'
  rw [show AC ⊓ BC = T by unfold AC BC T; order] at ec'
  have ebc := finrank_sup_add_finrank_inf_eq Y.B Y.C
  have eabc := finrank_sup_add_finrank_inf_eq Y.A (Y.B ⊔ Y.C)
  rw [show Y.A ⊓ (Y.B ⊔ Y.C) = AB ⊔ AC from le_antisymm h (den_le Y)] at eabc
  have count : t.card + ab.card + ac.card + bc.card + a.card + b.card + c.card +
      d.card = finrank K V := by
    unfold S at cd
    unfold BC at ebc cbc eb' ec' cb cc
    omega
  have upper : s.card ≤ finrank K V := by
    rw [←count]
    have sub : s ⊆ t ∪ ab ∪ ac ∪ bc ∪ a ∪ b ∪ c ∪ d := by
      intro x hx
      simp only [s,sa,sb,sc,Finset.mem_union] at hx ⊢
      clear * - hx
      tauto
    apply (Finset.card_le_card sub).trans
    repeat' first | exact le_rfl | refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  have lower := finrank_span_le_card (R:=K) (s : Set V)
  rw [es,finrank_top] at lower
  have cost : s.card = finrank K V := le_antisymm upper (by simpa using lower)
  refine ⟨s,es,cost,⟨sa,?_,ea⟩,⟨sb,?_,eb⟩,⟨sc,?_,ec⟩⟩ <;> intro x hx <;>
    simp only [s, Finset.mem_union] <;> clear * - hx <;> tauto

end TripleDefect
