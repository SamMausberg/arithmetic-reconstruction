import Arithmetic.Bases.Arrays.RotaCountBudget
import Arithmetic.Bases.RepeatedPoints.RotaFullDef

/-! Weighted counting of flats. The label weight of a point can be
arbitrary and the target family need not consist of hyperplanes. -/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Full
open Girth Girth.Count
variable {β ι : Type*} [Fintype β] [Fintype ι]

lemma incidence_upper (L : Finset (Set β)) (U : Set β) (b : ℕ)
    (hu : ∀ z ∈ U, degree L z ≤ b) :
    ∑ H ∈ L, (U ∩ H).ncard ≤ U.ncard * b := by
  rw [← sum_degree]
  exact (sum_le_sum (g := fun _ => b) (fun z hz => hu z (Set.mem_toFinset.mp hz))).trans_eq
    (by simp [Set.ncard_eq_toFinset_card'])

theorem weighted_step (T : ι → Set β) (L : Finset (Set β)) (F G : Set β) (s b : ℕ)
    (hT : ∀ i, T i ⊆ F)
    (hl : ∀ H ∈ L, loss T H ≤ s) (hu : ∀ z ∈ F \ G, degree L z ≤ b) :
    (loss T G - s) * L.card ≤ loss T G * b := by
  have hh (H : Set β) (hH : H ∈ L) :
      loss T G - s ≤ ∑ i, ((T i \ G) ∩ H).ncard := by
    apply Nat.sub_le_iff_le_add.mpr
    apply le_trans _ (Nat.add_le_add_left (hl H hH) _)
    unfold loss
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply le_trans _ (Set.ncard_union_le _ _)
    refine Set.ncard_le_ncard ?_
    rintro x hx
    by_cases h : x ∈ H
    · exact .inl ⟨hx,h⟩
    exact .inr ⟨hx.1,h⟩
  calc
    _ = ∑ _H ∈ L, (loss T G - s) := by simp [Nat.mul_comm]
    _ ≤ ∑ H ∈ L, ∑ i, ((T i \ G) ∩ H).ncard := sum_le_sum hh
    _ = ∑ i, ∑ H ∈ L, ((T i \ G) ∩ H).ncard := sum_comm
    _ ≤ ∑ i, (T i \ G).ncard * b :=
      sum_le_sum (fun i _ => incidence_upper L _ b (fun z hz => hu z ⟨hT i hz.1,hz.2⟩))
    _ = _ := by rw [loss,sum_mul]

lemma small_step (L : Finset (Set β)) (F G : Set β) (b N : ℕ)
    (hN : Fintype.card β ≤ N) (hb : 1 ≤ b)
    (hL : ∀ H ∈ L, G ⊆ H ∧ H ⊆ F)
    (hu : ∀ z ∈ F \ G, degree L z ≤ b) : L.card ≤ (N+1) * b := by
  have hl (H) (hh : H ∈ L.erase G) : 1 ≤ ((F \ G) ∩ H).ncard := by
    obtain ⟨hne,hH⟩ := mem_erase.mp hh
    obtain ⟨hg,hf⟩ := hL H hH
    obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset (show G ⊂ H from
      ⟨hg,fun hg' => hne (Set.Subset.antisymm hg' hg)⟩)
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,⟨hf hx,hx'⟩,hx⟩
  have hc (z) (hz : z ∈ F \ G) : degree (L.erase G) z ≤ b :=
    (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hu z hz)
  have hh := incidence_bound (L.erase G) (F \ G) 1 b hl hc
  have hf : (F \ G).ncard ≤ N := by
    rw [← Nat.card_eq_fintype_card] at hN
    exact (Set.ncard_le_card _).trans hN
  rw [one_mul,card_erase_eq_ite] at hh
  have hm := Nat.mul_le_mul_right b hf
  rw [Nat.add_mul,one_mul]
  split at hh <;> omega

end Rota.Full
