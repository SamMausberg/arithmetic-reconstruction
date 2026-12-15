import Arithmetic.Bases.Types.RotaSageLabels

/-!
# From a projected prefix to an integral family of bases

Only contractions by subsets of the final basis are needed. In
particular there are at most two to the rank many tests. The same
conclusion includes the empty prefix, with all rows of the last type.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat
universe u
variable {α κ : Type u} [DecidableEq α] [DecidableEq κ] [Fintype κ]
    {R : Rank α} {n k s d : ℕ} {A : κ → Finset α} {D : Finset α} {a : κ → ℕ}

def AllPrefixes : Prop :=
  ∀ (β κ τ : Type u) [DecidableEq β] [Fintype β] [Fintype κ] [DecidableEq κ]
    [Fintype τ], PrefixAssertion β κ τ

private lemma raw_prefix (pfx : AllPrefixes.{u}) (hk : 100 ≤ k)
    (hn : threshold k (Fintype.card κ) ≤ n) (ha : ∑ u, a u = s) (hsn : s ≤ n)
    (hd : n ≤ k*(n-s)) (hdense : ∀ u, n ≤ k*a u) (hr : Bound R n)
    (hA : ∀ u, Basis R n (A u)) (hD : Basis R n D) :
    ∃ V : Fin n → Finset (Bundle A),
      (∀ j u, ((V j).filter (fun x ↦ x.1 = u)).card = a u) ∧
      (∀ x, freq V x = a x.1) ∧
      ∀ F ⊆ D, s * (n - R F) ≤ ∑ j, R.contract F ((V j).image unlabel) := by
  by_cases ht : 0 < Fintype.card κ
  · have hn' : 0 < n := lt_of_lt_of_le (threshold_pos hk) hn
    have ht' : Fintype.card κ ≤ k := by
      apply Nat.le_of_mul_le_mul_right _ hn'
      have hh := sum_le_sum (s := univ) (fun u _ ↦ hdense u)
      rw [sum_const,card_univ,smul_eq_mul,←mul_sum,ha] at hh
      exact hh.trans (Nat.mul_le_mul_left _ hsn)
    let f : Bundle A → α := unlabel
    let T := ↥D.powerset
    have hT : Fintype.card T ≤ 2^n := by
      unfold T
      rw [Fintype.card_coe,card_powerset,hD.size]
    let P (F : T) := induced_projection f hr F.val
    obtain ⟨V,hq,hf,hcov⟩ := pfx _ _ _ (induced R f) Sigma.fst a n k s P hk ht ht' hn hT
      ha hsn hd hdense (induced_bound f hr) (fibre_basis hA)
    refine ⟨V,hq,hf,?_⟩
    intro F hF
    have h := hcov ⟨F,mem_powerset.mpr hF⟩
    simpa only [P,induced_projection,induced_apply,f] using h
  · have he : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by omega)
    have hz : s = 0 := by simpa only [sum_of_isEmpty] using ha.symm
    refine ⟨fun _ ↦ ∅,fun _ u ↦ isEmptyElim u,fun x ↦ isEmptyElim x.1,?_⟩
    simp [hz]

lemma with_last (pfx : AllPrefixes.{u}) (hk : 100 ≤ k)
    (hn : threshold k (Fintype.card κ) ≤ n) (ha : (∑ u, a u) + d = n)
    (hd : n ≤ k*d) (hdense : ∀ u, n ≤ k*a u) (hr : Bound R n)
    (hA : ∀ u, Basis R n (A u)) (hD : Basis R n D) :
    ∃ (V : κ → Fin n → Finset α) (Q : Fin n → Finset α),
      (∀ u, Profile (A u) (V u) (a u) (a u)) ∧ Profile D Q d d ∧
      ∀ j, R ((univ.biUnion fun u ↦ V u j) ∪ Q j) = n := by
  let s := ∑ u, a u
  have hsn : s + d = n := ha
  have hn' : 0 < n := lt_of_lt_of_le (threshold_pos hk) hn
  letI : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨V,hq,hf,hcov⟩ := raw_prefix pfx hk hn (a := a) (s := s) rfl (by omega)
    (by rw [show n-s = d by omega]; exact hd) hdense hr hA hD
  let P (j) := (V j).image unlabel
  have hp (u) := section_profile V a hq hf u
  have hsize (j) : (P j).card + d ≤ n := by
    change ((V j).image unlabel).card + d ≤ n
    rw [←section_union]
    have h := card_biUnion_le (s := univ) (t := fun u ↦ sectionAt V u j)
    have h' : (∑ u, (sectionAt V u j).card) = s :=
      sum_congr rfl fun u _ ↦ (hp u).size j
    rw [h'] at h
    exact (Nat.add_le_add_right h _).trans_eq hsn
  obtain ⟨Q,⟨hs,hsize',hfreq⟩,hfull⟩ := Sage.complete_restricted hr hD
    (P := P) (s := s) (t := d) (w := fun _ ↦ d) hcov
    (by rw [Fintype.card_fin,hsn]) (by simp) hsize
  refine ⟨sectionAt V,Q,hp,⟨hs,hsize',hfreq⟩,?_⟩
  intro j
  rw [section_union]
  exact hfull j

end Rota.Dense
