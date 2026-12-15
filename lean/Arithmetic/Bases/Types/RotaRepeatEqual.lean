import Arithmetic.Bases.Types.RotaRepeatPatch

/-! Alternating two and three groups of four removes the parity obstruction. -/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Repeat
open Binary

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    {R : Rank α} {A B C D X Y : Finset α} {P Q : ι → Finset α}
    {n m a b c d u v s t l : ℕ}

private lemma rotate23 {T : ι → Finset α}
    (h : Profile A (Sum.elim (Sum.elim P Q) T) t l) :
    Profile A (Sum.elim (Sum.elim P T) Q) t l := by
  have hsub := h.sub
  have hsize := h.size
  refine ⟨?_,?_,?_⟩
  · rintro ((i|i)|i)
    · exact hsub (.inl (.inl i))
    · exact hsub (.inr i)
    · exact hsub (.inl (.inr i))
  · rintro ((i|i)|i)
    · exact hsize (.inl (.inl i))
    · exact hsize (.inr i)
    · exact hsize (.inl (.inr i))
  · intro x hx
    rw [← h.count x hx,freq_elim,freq_elim,freq_elim,freq_elim]
    omega

private lemma rotate31 {T : ι → Finset α}
    (h : Profile A (Sum.elim (Sum.elim P Q) T) t l) :
    Profile A (Sum.elim (Sum.elim T P) Q) t l := by
  have hsub := h.sub
  have hsize := h.size
  refine ⟨?_,?_,?_⟩
  · rintro ((i|i)|i)
    · exact hsub (.inr i)
    · exact hsub (.inl (.inl i))
    · exact hsub (.inl (.inr i))
  · rintro ((i|i)|i)
    · exact hsize (.inr i)
    · exact hsize (.inl (.inl i))
    · exact hsize (.inl (.inr i))
  · intro x hx
    rw [← h.count x hx,freq_elim,freq_elim,freq_elim,freq_elim]
    omega

private lemma split_mixed (hr : Bound R (4*m)) (hA : Basis R (4*m) A)
    (hB : Basis R (4*m) B) (hC : Basis R (4*m) C) :
    ∃ U V W : Bool → Finset α, Profile A U 1 (2*m) ∧ Profile B V 1 (2*m) ∧
      Profile C W 1 (2*m) ∧ R (U true ∪ V true) = 4*m ∧
      R (U false ∪ W true) = 4*m ∧ R (V false ∪ W false) = 4*m ∧
      R (U false ∪ V false) = 4*m := by
  have hn : 4*m = 2*(2*m) := by omega
  obtain ⟨U,V,hU,hV,hfull⟩ := half_mix (n := 2*m) (hn ▸ hr) (hn ▸ hA) (hn ▸ hB)
  rw [← hn] at hfull
  let Z (b : Bool) := if b then U false else V false
  have hZ : Covers R (4*m) Z 1 := by
    intro F
    rw [one_mul,Fintype.sum_bool,← rank_project (hfull false) hr F]
    exact (R.contract F).subadd _ _
  have hz (i : Bool) : (Z i).card ≤ 4*m - 2*m := by
    cases i <;> simp [Z,hU.size,hV.size] <;> omega
  obtain ⟨W,hW,hW'⟩ := complete (t := 1) (l := 2*m) hr hC hZ
    (by decide) (by simp;omega) (by omega) hz
  exact ⟨U,V,W,hU,hV,hW,hfull _,hW' true,hW' false,hfull _⟩

lemma patches (hr : Bound R (4*m)) (hA : Basis R (4*m) A)
    (hB : Basis R (4*m) B) (hC : Basis R (4*m) C) :
    Patch R m 2 A B C ∧ Patch R m 3 A B C := by
  obtain ⟨U,V,W,hU,hV,hW,h₁,h₂,h₃,h₄⟩ := split_mixed hr hA hB hC
  obtain ⟨X₁,Y₁,Z₁,hX₁,hY₁,hZ₁,hc₁⟩ :=
    quartet hr (hU.size true) (hV.size true) h₁ hC
  constructor
  · obtain ⟨X₄,Y₄,Z₄,hX₄,hY₄,hZ₄,hc₄⟩ :=
      quartet hr (hU.size false) (hV.size false) h₄ hC
    exact patch_of (by decide) (hU.join hX₁ hX₄) (hV.join hY₁ hY₄) (hZ₁.append hZ₄)
      (hc₁.append hc₄)
  · obtain ⟨X₂,Z₂,Y₂,hX₂,hZ₂,hY₂,hc₂⟩ :=
      quartet hr (hU.size false) (hW.size true) h₂ hB
    obtain ⟨Y₃,Z₃,X₃,hY₃,hZ₃,hX₃,hc₃⟩ :=
      quartet hr (hV.size false) (hW.size false) h₃ hA
    exact patch_of (by decide) ((hU.join hX₁ hX₂).append hX₃)
      (rotate23 ((hV.join hY₁ hY₃).append hY₂))
      (rotate31 ((hW.join hZ₂ hZ₃).append hZ₁))
      ((hc₁.append hc₂.last).append hc₃.turn)

lemma every_patch (h : Patch R m 2 A B C ∧ Patch R m 3 A B C)
    (ht : 2 ≤ t) : Patch R m t A B C := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h₂ : t = 2
    · exact h₂ ▸ h.1
    by_cases h₃ : t = 3
    · exact h₃ ▸ h.2
    have hh := (ih (t-2) (by omega) (by omega)).append h.1
    rwa [Nat.sub_add_cancel ht] at hh

theorem four_equal (hm : 2 ≤ m) (hr : Bound R (4*m)) (hA : Basis R (4*m) A)
    (hB : Basis R (4*m) B) (hC : Basis R (4*m) C) (hD : Basis R (4*m) D) :
    Four R (4*m) A B C D m m m m := by
  letI : NeZero (4*m) := ⟨by omega⟩
  obtain ⟨X,Y,Z,hx,hy,hz,hc⟩ := every_patch (patches hr hA hB hC) hm
  rw [show 3*m = m+m+m by omega] at hc
  exact finish_four (Fintype.card_fin _) (by omega) hr hD hx hy hz hc

end Rota.Repeat
