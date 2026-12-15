import Arithmetic.Bases.Binary.RotaBinarySwitch

/-!
# Simultaneous binary requests in two polymatroids

Two balanced systems of spanning pairs have a common feasible word,
except when both are split and the two orientations have odd Hamming
distance. The exception is exact.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι : Type*} [DecidableEq ι] {R S : Rank (Side ι)} {I : Finset ι}
variable {i : ι} {b : Bool}

theorem common_of_pin (hi : i ∈ I) (hr : 0 < R {(i,b)}) (hs : 0 < S {(i,b)})
    (hc : Common (R.pin (i,b) hr) (S.pin (i,b) hs) (I.erase i)) : Common R S I := by
  obtain ⟨w, hw, hw'⟩ := hc
  exact ⟨setBit w i b, (feas_pin_setBit hi hr _).mp hw, (feas_pin_setBit hi hs _).mp hw'⟩

theorem common_of_pin_conflict (hR : Valid R I) (hS : Valid S I)
    (bR : Balanced R I) (bS : Balanced S I) (hi : i ∈ I)
    (hc : Conflict (R.pin (i,b) (bR.pos hi b)) (S.pin (i,b) (bS.pos hi b)) (I.erase i)) :
    Common R S I := by
  obtain ⟨u, v, hu, hv, hg⟩ := hc
  let h := R.pin (i,b) (bR.pos hi b) (sel (I.erase i) u)
  have he : (I.erase i).card = 2 * h := hu.1.symm
  have hp : 0 < h := by
    have := match_miss (I.erase i) u v
    unfold OddGap at hg
    omega
  have tR : Turns R (R.pin (i,!b) (bR.pos hi (!b))) (I.erase i) i b h u :=
    ⟨notMem_erase _ _, he, hp, by rwa [insert_erase hi], by rwa [insert_erase hi], hu, rfl⟩
  have tS : Turns S (S.pin (i,!b) (bS.pos hi (!b))) (I.erase i) i b h v :=
    ⟨notMem_erase _ _, he, hp, by rwa [insert_erase hi], by rwa [insert_erase hi], hv, rfl⟩
  exact common_of_pin hi _ _ (tR.common tS hg)

/-- Balanced spanning binary systems synchronize up to an explicit parity obstruction. -/
theorem common_or_conflict (hR : Valid R I) (hS : Valid S I)
    (bR : Balanced R I) (bS : Balanced S I) : Common R S I ∨ Conflict R S I := by
  induction I using Finset.strongInductionOn generalizing R S
  case _ I ih =>
    by_cases hn : Common R S I
    · exact .inl hn
    obtain rfl | hne := I.eq_empty_or_nonempty
    · exact .inl ⟨fun _ ↦ true, by simp [Feas], by simp [Feas]⟩
    by_cases hr : ∃ u, SplitAt R I u
    · obtain ⟨u, hu⟩ := hr
      exact .inr (conflict_of_split hu hR hS bS hn)
    by_cases hs : ∃ v, SplitAt S I v
    · obtain ⟨v, hv⟩ := hs
      exact .inr (conflict_of_split hv hS hR bR (fun h ↦ hn h.swap)).swap
    obtain ⟨i, hi, b, br, bs⟩ :=
      (common_or_pin hR hS bR bS (card_pos.mpr hne) hr hs).resolve_left hn
    rcases ih _ (erase_ssubset hi) (hR.pin hi _) (hS.pin hi _) br bs with hc | hc
    · exact .inl (common_of_pin hi _ _ hc)
    exact .inl (common_of_pin_conflict hR hS bR bS hi hc)

/-- Exact criterion for a common feasible word. -/
theorem common_iff_not_conflict (hR : Valid R I) (hS : Valid S I)
    (bR : Balanced R I) (bS : Balanced S I) : Common R S I ↔ ¬ Conflict R S I :=
  ⟨fun h hc ↦ hc.not_common hR hS h,
    fun hn ↦ (common_or_conflict hR hS bR bS).resolve_right hn⟩

end Rota.Binary
