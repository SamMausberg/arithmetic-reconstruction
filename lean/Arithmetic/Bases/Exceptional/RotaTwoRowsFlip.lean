import Arithmetic.Bases.Exceptional.RotaTwoRowsPart

/-!
# Repairing an odd split obstruction at one slot

If a nonparallel pair is available on the same physical side at a slot,
reverse the required comparison there. The odd parity becomes even. We can
prescribe this pair while keeping all other comparisons unchanged.
-/
open Finset Rota.Binary
open scoped Classical

noncomputable section
namespace Rota.TwoRows

variable {ι α : Type*} [DecidableEq α] [DecidableEq ι]
variable {Q : ι → Rank α} {B C : Finset α} {c : ι → α → Bool}
variable {u v w : Word ι} {I : Finset ι} {i : ι} {x y : α} {h : ℕ}

theorem gap_flip (hg : OddGap I u v) (hi : i ∈ I) : ¬ OddGap I u (flip v i) := by
  have h1 : score I u v + (misses I u v).card = I.card := match_miss _ _ _
  have h2 : score I u (flip v i) + (misses I u (flip v i)).card = I.card := match_miss _ _ _
  unfold OddGap at *
  by_cases he : v i = u i
  · have := score_flip_down hi he
    omega
  have := score_flip_up hi he
  omega

theorem score_flip (hi : i ∈ I) (u w : Word ι) :
    score I u (flip w i) = score I (flip u i) w := by
  rw [score_erase hi, score_erase hi (flip u i) w]
  have he {z : Word ι} : ∀ j ∈ I.erase i, flip z i j = z j :=
    fun j hj ↦ flip_other _ (mem_erase.mp hj).1
  rw [score_congr u he, score_comm _ (flip u i), score_congr w he, score_comm _ w u,
    flip_self, flip_self]
  cases w i <;> cases u i <;> simp

theorem middle_flip (he : I.card = 2 * h) (hg : OddGap I u v) (hi : i ∈ I) (b : Bool) :
    ∃ w, score I u w = h ∧ score I v (flip w i) = h ∧ w i = b := by
  obtain ⟨w, hw, hw'⟩ := middle_pair he (gap_flip hg hi)
  by_cases hb : w i = b
  · exact ⟨w, hw, by rwa [score_flip hi], hb⟩
  have := score_opposite_add I u w
  have := score_opposite_add I (flip v i) w
  exact ⟨opposite w, by omega, by rw [score_flip hi]; omega,
    by rw [opposite_apply, Bool.eq_not_of_ne hb, Bool.not_not]⟩

variable [Fintype ι]

theorem completes_of_reversal [Nonempty α]
    (hB : B.card = Fintype.card ι) (hC : C.card = Fintype.card ι)
    (hc : ∀ i, Separates (Q i) (B ∪ C) (c i))
    (hu : SplitAt (sys B c) univ u) (hv : SplitAt (sys C (reverse c)) univ v)
    (hg : OddGap univ u v) (hx : x ∈ B) (hy : y ∈ C)
    (hxy : c i x ≠ reverse c i y) (hind : 2 ≤ Q i {x,y}) : Completes Q B C := by
  obtain ⟨w, hw, hw', he⟩ := middle_flip hu.1.symm hg (mem_univ i) (c i x)
  have hfw : Feas (sys B c) univ w := (hu.feas_iff (valid hB c)).mpr (by rw [hw, hu.1])
  have hfw' : Feas (sys C (reverse c)) univ (flip w i) :=
    (hv.feas_iff (valid hC _)).mpr (by rw [hw', hu.1])
  have he' : reverse c i y = flip w i i := by
    rw [flip_self, he, Bool.eq_not_of_ne (Ne.symm hxy)]
  obtain ⟨s, hs, hs'⟩ := prescribe hB hu hfw hx he.symm
  obtain ⟨t, ht, ht'⟩ := prescribe hC hv hfw' hy he'
  refine ⟨s, t, hs.toOrders, ht.toOrders, fun j ↦ ?_⟩
  by_cases hj : j = i
  · rw [hj, hs', ht']
    exact hind
  exact complete_slot (hc j) hs ht (flip_other _ hj).symm

end Rota.TwoRows
