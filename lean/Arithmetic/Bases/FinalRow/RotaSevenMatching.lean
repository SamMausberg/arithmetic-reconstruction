import Arithmetic.Bases.FinalRow.RotaSevenClasses
import Arithmetic.Bases.Arrays.RotaRegularPad

/-! Counting the diagonal classes and selecting a common transversal. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

open Regular
variable {E A : Type*} [Fintype E] [Fintype A]

def deg (f : E → A) (a : A) : ℕ := {x | f x = a}.ncard

theorem total_deg (f : E → A) : ∑ a, deg f a = Fintype.card E := by
  have h := count_all Set.univ f
  simpa [part,deg,ncard_univ,Nat.card_eq_fintype_card] using h.symm

namespace Table
variable (X : Table K)

def footprint (a : Idx) := (X.vec a).support

lemma sizes (s : Set Idx) :
    deg X.footprint s ≤ deg X.name s ∧ deg X.footprint s ≤ 2 := by
  by_cases h : ∃ a, X.footprint a = s
  · obtain ⟨a,rfl⟩ := h
    have he : deg X.name (X.footprint a) = (X.footprint a).ncard :=
      congrArg Set.ncard (X.part_eq a)
    obtain ⟨i,hi⟩ := X.label a
    by_cases hb : ∃ b, b ≠ a ∧ X.footprint b = X.footprint a
    · obtain ⟨b,hba,hb⟩ := hb
      have bi : (X.vec b).live i := show i ∈ X.footprint b from by rw [hb]; exact hi
      have hc : {b | X.footprint b = X.footprint a} ⊆ {a,b} := by
        intro c h
        have ci : (X.vec c).live i := show i ∈ X.footprint c from by
          rw [show X.footprint c = _ from h]; exact hi
        exact X.third hba.symm hi bi ci
      have hd := (ncard_mono hc).trans_eq (ncard_pair hba.symm)
      rw [he,show (X.footprint a).ncard = 2 from ((X.sep a b hba.symm).shared hi bi).2]
      exact ⟨hd,hd⟩
    have hc : {b | X.footprint b = X.footprint a} ⊆ {a} := by
      intro b h
      by_contra hne
      exact hb ⟨b,hne,h⟩
    have hd : deg X.footprint (X.footprint a) ≤ 1 := (ncard_mono hc).trans_eq (ncard_singleton _)
    have h₀ : 0 < (X.footprint a).ncard := (ncard_pos (Set.toFinite _)).mpr ⟨i,hi⟩
    omega
  have he : {x | X.footprint x = s} = ∅ := eq_empty_of_forall_notMem (fun a ha => h ⟨a,ha⟩)
  simp [deg,he]

lemma bound (s : Set Idx) : deg X.name s ≤ 2 := by
  have he := (Finset.sum_eq_sum_iff_of_le
    (fun i (_ : i ∈ Finset.univ) => (X.sizes i).1)).mp
    ((total_deg X.footprint).trans (total_deg X.name).symm)
  rw [← he s (Finset.mem_univ _)]
  exact (X.sizes s).2

end Table

abbrev Missing (f : E → A) := Σ a, Fin (2 - deg f a)

def extraEnd (f : E → A) : E ⊕ Missing f → A := Sum.elim f Sigma.fst

lemma full {f : E → A} (hf : ∀ a, deg f a ≤ 2) (a : A) :
    {x | extraEnd f x = a}.ncard = 2 := by
  rw [sum_card]
  change deg f a + {x : Missing f | x.fst = a}.ncard = 2
  rw [sigma_card,Nat.card_fin]
  exact Nat.add_sub_of_le (hf a)

lemma missing_size {f : E → A} (hf : ∀ a, deg f a ≤ 2) :
    Fintype.card E + Fintype.card (Missing f) = Fintype.card A * 2 := by
  have he := total_deg (extraEnd f)
  rw [Fintype.card_sum] at he
  rw [← he]
  have h (a : A) : deg (extraEnd f) a = 2 := full hf a
  simp [h]

omit [Fintype E] [Fintype A] in
lemma degree_after {B : Type*} (f : E → A) (e : B ≃ E) (a : A) :
    deg (f ∘ e) a = deg f a := by
  have h : e '' {x | (f ∘ e) x = a} = {x | f x = a} := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    simp
  unfold deg
  rw [← h,ncard_image_of_injective _ e.injective]

theorem color_two {f g : E → A} (hf : ∀ a, deg f a ≤ 2) (hg : ∀ a, deg g a ≤ 2) :
    ∃ c : E → Fin 2, ∀ i j, c i = c j → i ≠ j → f i ≠ f j ∧ g i ≠ g j := by
  let e : Missing f ≃ Missing g := Fintype.equivOfCardEq
    (Nat.add_left_cancel ((missing_size hf).trans (missing_size hg).symm))
  let q : E ⊕ Missing f ≃ E ⊕ Missing g := Equiv.sumCongr (Equiv.refl E) e
  have hr (a : A) : deg (extraEnd g ∘ q) a = 2 :=
    (degree_after _ _ _).trans (full hg a)
  obtain ⟨c,hc,hd⟩ := edge_color (full hf) (r := extraEnd g ∘ q) hr
  refine ⟨fun i => c (.inl i),?_⟩
  intro i j he hn
  constructor
  · intro h
    exact hn (Sum.inl.inj ((hc (f j)).injOn h rfl he))
  intro h
  exact hn (Sum.inl.inj ((hd (g j)).injOn h rfl he))

end Rota.Seven
