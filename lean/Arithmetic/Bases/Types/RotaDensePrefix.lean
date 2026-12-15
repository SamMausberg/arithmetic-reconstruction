import Arithmetic.Bases.Types.RotaDenseGuard
import Arithmetic.Bases.Types.RotaDenseMix
import Arithmetic.Bases.Types.RotaSageLabels

/-! # A fixed prefix valid before the final repeated basis is supplied -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

/-- A single family of columns passes every projected rank test, regardless
of the number of projections. -/
theorem simultaneous {α κ τ : Type*} [DecidableEq α] [Fintype α] [Fintype κ] [DecidableEq κ]
    (R : Rank α) (c : α → κ) (a : κ → ℕ) (n k s : ℕ) (P : τ → Projection R n)
    (hk : 100 ≤ k) (ht : 0 < Fintype.card κ) (ht' : Fintype.card κ ≤ k)
    (hn : threshold k (Fintype.card κ) ≤ n)
    (hc : ∑ u, a u = s) (hs : s ≤ n) (hd : n ≤ k*(n-s)) (ha : ∀ u, n ≤ k*a u)
    (hr : Bound R n) (hb : ∀ u, Basis R n (univ.filter (fun x ↦ c x = u))) :
    ∃ V : Fin n → Finset α,
      (∀ j u, ((V j).filter (fun x ↦ c x = u)).card = a u) ∧
      (∀ x, freq V x = a (c x)) ∧
      ∀ z, s * (P z).q ≤ ∑ j, (P z).r (V j) :=
  projected_of (mix α κ) (guard α κ τ) R c a n k s P hk ht ht' hn hc hs hd ha hr hb

theorem projected_prefix (α κ τ : Type*) [DecidableEq α] [Fintype α] [Fintype κ]
    [DecidableEq κ] [Fintype τ] : PrefixAssertion α κ τ :=
  fun R c a n k s P hk ht ht' hn _ ↦ simultaneous R c a n k s P hk ht ht' hn

variable {α κ : Type*} [DecidableEq α] [DecidableEq κ] [Fintype κ]
    {R : Rank α} {n k s d : ℕ} {A : κ → Finset α} {a : κ → ℕ}

/-- The assertions for the actual ground points, which may coincide across types.
The resulting profiles can be assigned to individual rows by Repeat.assign. -/
theorem covered (hk : 100 ≤ k) (hn : threshold k (Fintype.card κ) ≤ n)
    (ha : ∑ u, a u = s) (hs : s ≤ n) (hd : n ≤ k*(n-s)) (hdense : ∀ u, n ≤ k*a u)
    (hr : Bound R n) (hA : ∀ u, Basis R n (A u)) :
    ∃ V : κ → Fin n → Finset α, (∀ u, Profile (A u) (V u) (a u) (a u)) ∧
      Covers R n (fun j ↦ univ.biUnion fun u ↦ V u j) s := by
  have hn' := (threshold_pos hk).trans_le hn
  by_cases ht : 0 < Fintype.card κ
  · have ht' : Fintype.card κ ≤ k := by
      apply Nat.le_of_mul_le_mul_right _ hn'
      have hh := sum_le_sum (s := univ) (fun u _ ↦ hdense u)
      rw [sum_const,card_univ,smul_eq_mul,←mul_sum,ha] at hh
      exact hh.trans (Nat.mul_le_mul_left _ hs)
    let f : Bundle A → α := unlabel
    obtain ⟨V,hq,hf,hcov⟩ := simultaneous (induced R f) Sigma.fst a n k s
      (induced_projection f hr) hk ht ht' hn ha hs hd hdense (induced_bound f hr)
      (fibre_basis hA)
    refine ⟨sectionAt V,section_profile V a hq hf,?_⟩
    intro F
    simp_rw [section_union]
    simpa only [induced_projection,induced_apply,f] using hcov F
  · have he : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by omega)
    have hz : s = 0 := by simpa only [sum_of_isEmpty] using ha.symm
    refine ⟨fun _ _ ↦ ∅,fun u ↦ isEmptyElim u,?_⟩
    intro F
    simp [hz]

/-- The completion basis may be chosen after all the prefix profiles. -/
theorem before_last (hk : 100 ≤ k) (hn : threshold k (Fintype.card κ) ≤ n)
    (ha : (∑ u, a u) + d = n) (hd : n ≤ k*d) (hdense : ∀ u, n ≤ k*a u)
    (hr : Bound R n) (hA : ∀ u, Basis R n (A u)) :
    ∃ V : κ → Fin n → Finset α, (∀ u, Profile (A u) (V u) (a u) (a u)) ∧
      ∀ D, Basis R n D → ∃ Q : Fin n → Finset α, Profile D Q d d ∧
        ∀ j, R ((univ.biUnion fun u ↦ V u j) ∪ Q j) = n := by
  let s := ∑ u, a u
  have hs : s+d = n := ha
  have hn' := (threshold_pos hk).trans_le hn
  letI : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨V,hV,hcov⟩ := covered (a := a) (s := s) hk hn rfl (by omega)
    (by rw [show n-s = d by omega]; exact hd) hdense hr hA
  refine ⟨V,hV,?_⟩
  intro D hD
  refine complete hr hD hcov (by rw [Fintype.card_fin,hs]) (by rw [Fintype.card_fin])
    (by omega) ?_
  intro j
  have h := card_biUnion_le (s := univ) (t := fun u ↦ V u j)
  have h' : (∑ u, (V u j).card) = s := sum_congr rfl fun u _ ↦ (hV u).size j
  exact h.trans (h'.le.trans (by omega))

end Rota.Dense
