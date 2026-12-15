import Arithmetic.Rank.Profiles.ProfilePacking
import Arithmetic.Bases.Arrays.RotaExchange

/-!
# Labelled rainbow columns are an exact polynomial rank problem

The full packing problem is expressed by a zero minimum at block size one.
No assertion that this minimum is always zero is assumed or made.
-/
noncomputable section
universe u

namespace Profile.Family
open Finset

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (F : Family α β)

/-- Up to width times N columns, with each label occurring exactly N times. -/
def Covers (N : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (y : J → β), Fintype.card J ≤ F.width * N ∧
    ∀ e, (∑ j, if e ∈ F.patterns (y j) then 1 else 0) = N

theorem gap_zero_iff_cover (N : ℕ) : F.gap N = 0 ↔ F.Covers N := by
  classical
  rw [F.zero_iff]
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨Σ i, Fin (x i), inferInstance, Sigma.fst, ?_, ?_⟩
    · simpa only [Fintype.card_sigma, Fintype.card_fin] using hx
    · intro e
      rw [Fintype.sum_sigma]
      rw [← he e]
      unfold used
      apply sum_congr rfl
      intro i _
      by_cases hp : e ∈ F.patterns i <;> simp [hp]
  · rintro ⟨J, _, y, hy, he⟩
    let x := fun i ↦ (univ.filter fun j ↦ y j = i).card
    refine ⟨x, ?_, ?_⟩
    · have h := sum_fiberwise univ y (fun _ ↦ 1 : J → ℕ)
      simp only [sum_const, smul_eq_mul, mul_one, card_univ] at h
      exact h.le.trans hy
    · intro e
      rw [← he e, ← sum_fiberwise univ y]
      refine sum_congr rfl ?_
      intro i _
      rw [sum_congr rfl (g := fun _ ↦ if e ∈ F.patterns i then 1 else 0)
        (fun j hj ↦ by rw [(mem_filter.mp hj).2])]
      simp [x]

theorem one_iff :
    F.gap 1 = 0 ↔ ∃ (J : Type) (_ : Fintype J) (y : J → β), Fintype.card J ≤ F.width ∧
      ∀ e, ∃! j, e ∈ F.patterns (y j) := by
  classical
  rw [gap_zero_iff_cover]
  constructor
  · rintro ⟨J, hJ, y, hy, he⟩
    refine ⟨J, hJ, y, by simpa using hy, ?_⟩
    intro e
    have h := he e
    rw [← card_filter, card_eq_one] at h
    obtain ⟨j, hj⟩ := h
    have hk : ∀ k, e ∈ F.patterns (y k) ↔ k = j := by
      intro k
      simpa using (show k ∈ (univ.filter fun t ↦ e ∈ F.patterns (y t)) ↔ k ∈ ({j} : Finset J)
        from hj ▸ Iff.rfl)
    exact ⟨j, (hk j).mpr rfl, fun k h ↦ (hk k).mp h⟩
  · rintro ⟨J, hJ, y, hy, he⟩
    refine ⟨J, hJ, y, by simpa using hy, ?_⟩
    intro e
    obtain ⟨j, hj, hu⟩ := he e
    rw [← card_filter, card_eq_one]
    refine ⟨j, ?_⟩
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hu k, fun h ↦ h ▸ hj⟩

end Profile.Family

namespace Rota

open Finset Matroid

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]

def Pattern (M : Matroid α) (c : α → ι) := {s : Finset α //
  s.Nonempty ∧ M.Indep (s : Set α) ∧ Set.InjOn c (s : Set α)}

instance (M : Matroid α) (c : α → ι) : Fintype (Pattern M c) := by
  classical
  unfold Pattern
  infer_instance

def family (M : Matroid α) (c : α → ι) : Profile.Family α (Pattern M c) :=
  ⟨fun t ↦ t.val, Fintype.card ι, fun t ↦ t.property.1⟩

variable {M : Matroid α} {c : α → ι}

omit [DecidableEq α] [Fintype α] in
lemma card_of_base {S : Set α} [Fintype S] (hS : M.IsBase S)
    (hr : M.eRank = Fintype.card ι) :
    Fintype.card S = Fintype.card ι := by
  have h := hS.encard_eq_eRank.trans hr
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at h
  exact_mod_cast h

theorem one_hole_cost (hc : ∀ i, M.IsBase (fiber c i))
    (hr : M.eRank = Fintype.card ι) :
    (family M c).gap 1 = 0 ↔ RainbowPacking M c := by
  classical
  rw [Profile.Family.one_iff]
  constructor
  · rintro ⟨J, _, y, hj, he⟩
    change Fintype.card J ≤ Fintype.card ι at hj
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hj
    choose t ht hu using he
    let b := fun e ↦ f (t e)
    have hrain : ∀ x y, b x = b y → c x = c y → x = y := by
      intro x z h e
      have hx : x ∈ (y (t x)).val := ht x
      have hz : z ∈ (y (t z)).val := ht z
      rw [f.injective h] at hx
      exact (y (t z)).property.2.2 hx hz e
    refine ⟨b, ?_, hrain⟩
    intro j
    have hits : ∀ i, ∃ e, c e = i ∧ b e = j := by
      intro i
      let g : fiber c i → ι := fun e ↦ b e
      have hg : Function.Injective g := by
        rintro ⟨x, hx⟩ ⟨z, hz⟩ h
        exact Subtype.ext (hrain x z h ((show c x = i from hx).trans
          (show c z = i from hz).symm))
      have hs := ((Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hg, card_of_base (hc i) hr⟩).2
      obtain ⟨e, h⟩ := hs j
      exact ⟨e, e.property, h⟩
    obtain ⟨x, _, hbx⟩ := hits j
    have hi : M.Indep (fiber b j) := by
      refine (y (t x)).property.2.1.subset ?_
      intro z hz
      have hzx := f.injective ((show b z = j from hz).trans hbx.symm)
      rw [← hzx]
      exact ht z
    have hs : Function.Surjective (fun e : fiber b j ↦ c e.val) := by
      intro i
      obtain ⟨z, hz, hzb⟩ := hits i
      exact ⟨⟨z, hzb⟩, hz⟩
    apply hi.isBase_of_eRk_ge (Set.toFinite _)
    rw [hi.eRk_eq_encard, hr, Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
    exact_mod_cast Fintype.card_le_of_surjective _ hs
  · rintro ⟨b, hb, hh⟩
    have hne : ∀ j, (fiber b j).toFinset.Nonempty := by
      intro j
      apply card_pos.mp
      rw [Set.toFinset_card, card_of_base (hb j) hr]
      exact Fintype.card_pos_iff.mpr ⟨j⟩
    have hrain : ∀ j, Set.InjOn c (fiber b j) :=
      fun j x hx z hz he ↦ hh x z ((show b x = j from hx).trans (show b z = j from hz).symm) he
    let y : ι → Pattern M c := fun j ↦ ⟨(fiber b j).toFinset, hne j,
      by rw [Set.coe_toFinset]; exact (hb j).indep, by rw [Set.coe_toFinset]; exact hrain j⟩
    refine ⟨ι, inferInstance, y, le_rfl, ?_⟩
    intro e
    change ∃! j, e ∈ (fiber b j).toFinset
    simp [fiber]

theorem polynomial_square (M : Matroid α) (c : α → ι) :
    Profile.PolynomialProfile.{u} (family M c).gap :=
  (family M c).packing_profile

end Rota
end
