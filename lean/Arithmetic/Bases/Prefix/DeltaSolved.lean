import Arithmetic.Bases.Prefix.DeltaFlag
import Arithmetic.Bases.LabelledGirth.RotaGirthDef

/-! The labelled version with a colour function as in the common interface. -/
noncomputable section
open Set Function
namespace Rota.Delta
variable {α ι : Type*} {c : α → ι}

lemma layout_of_rows {A : ι → ι → α}
    (ha : ∀ i, BijOn (A i) univ {x | c x = i}) : Rota.Girth.Layout c A := by
  have hc : ∀ i j, c (A i j) = i := fun i j ↦ (ha i).mapsTo (mem_univ j)
  refine ⟨⟨?_,?_⟩,hc⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ he
    change A i j = A i' j' at he
    obtain rfl : i = i' := (hc i j).symm.trans ((congrArg c he).trans (hc i' j'))
    exact Prod.ext rfl ((ha i).injOn (mem_univ _) (mem_univ _) he)
  · intro x
    obtain ⟨j,_,hj⟩ := (ha (c x)).surjOn (show x ∈ {a | c a = c x} from rfl)
    exact ⟨(c x,j),hj⟩

/-- A common rank-two flag for all but two colour classes suffices. -/
theorem solved_of_rank_two_flag [Finite ι] {h δ : ℕ} {s t : ι}
    {M : Matroid α} {F : ℕ → Set α}
    (hd : δ ≤ 1) (hn : Nat.card ι = 2*(h+1)+δ)
    (hr : M.eRank = ↑(Nat.card ι)) (hst : s ≠ t)
    (hb : ∀ i, M.IsBase {x | c x = i}) (hf : Monotone F)
    (hrk : ∀ j ≤ h+1, M.eRk (F j) = ↑(2*j : ℕ))
    (ho : ∀ i, i ≠ s → i ≠ t → ∀ j ≤ h+1, ({x | c x = i} ∩ F j).ncard = 2*j) :
    Rota.Girth.Solved M c := by
  obtain ⟨A,ha,hc⟩ := rank_two_flag hd hn hr hst hb hf hrk ho
  exact ⟨A,layout_of_rows ha,hc⟩

end Rota.Delta
