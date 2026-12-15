import Arithmetic.Bases.LabelledGirth.RotaGirthLayout
import Arithmetic.Bases.LabelledGirth.RotaGirthLocalRows

noncomputable section
namespace Rota.Girth

variable {α ι : Type*} [Fintype α] [Fintype ι] {n : ℕ}
  {M : Matroid α} {c : α → ι}

theorem zero_deficit (hι : Fintype.card ι = n)
    (hM : M.E = Set.univ) (hr : rk M Set.univ = n) (hg : HighGirth M n 0)
    (hc : ∀ i, M.IsBase {x | c x = i}) : Solved M c := by
  classical
  have hb (i : ι) : (fiber c i).ncard = Fintype.card ι := by
    rw [hι]; exact base_sizes hM hr (hc i)
  obtain ⟨A,hA,_⟩ := layout_prescribed (D:=fun _ => ∅) hb
    (fun _ => Set.empty_subset _) (fun i _ => i)
    (fun i x => (Set.notMem_empty _ x.property).elim)
  refine ⟨A,hA,fun j => ?_⟩
  have hcard : (Pivot.col A j).ncard = n := by
    rw [Pivot.col,Set.ncard_range_of_injective (Pivot.layout_inj hA j),Nat.card_eq_fintype_card,hι]
  have hI := hg (Pivot.col A j) (by omega)
  apply hI.isBase_of_eRk_ge (Set.toFinite _)
  rw [M.eRank_def, hM, ← Pivot.eRk_cast, hr, ← Pivot.eRk_cast, rk_of_indep hI, hcard]

end Rota.Girth
