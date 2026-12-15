import Arithmetic.Bases.LabelledGirth.RotaGirthGlue

/-! Every matched block carries its own frozen quotient bases. -/
noncomputable section
namespace Rota.Girth
open Matroid

theorem plant_with_rows {α ι : Type*} [Fintype α] [Fintype ι]
    {n d a p : ℕ} {M : Matroid α} {c : α → ι}
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hc : ∀ i, M.IsBase {x | c x = i}) (S : Seeds n d a p M c) :
    ∃ T : PlantedData n d a p M c, ∀ i, {j | T.P i j}.ncard ≤ d := by
  have hr' (i : ι) : (fiber c i).ncard = Fintype.card ι :=
    (base_sizes hM hr (hc i)).trans hι.symm
  obtain ⟨g,hg,hd,hQ⟩ := S.pack
  obtain ⟨A,hA,hgA⟩ := layout_prescribed hr' S.row g hg
  let P (i j : ι) := ∃ z : S.D i, g i z = j
  have hf (j : ι) : (M.contract (S.F j)).IsBase {x | ∃ i, P i j ∧ A i j = x} := by
    convert hQ j using 1
    ext x
    constructor
    · rintro ⟨i,⟨z,rfl⟩,rfl⟩
      exact ⟨i,z,rfl,(hgA i z).symm⟩
    · rintro ⟨i,z,rfl,rfl⟩
      exact ⟨i,⟨z,rfl⟩,hgA i z⟩
  refine ⟨⟨S.F,ignored c S.block S.D,A,P,S.closed,S.high,S.spread,S.size,
    hA,?_,hf,?_,?_⟩,?_⟩
  · intro j
    have hq := (hf j).encard_eq_eRank.trans (S.qrank j)
    have h : {x | ∃ i, P i j ∧ A i j = x}.ncard = n - rk M (S.F j) := by
      rw [Set.ncard_def,hq,ENat.toNat_coe]
    have h' : Set.InjOn (fun i => A i j) {i | P i j} :=
      fun i _ i' _ h => (hA.2 i j).symm.trans ((congrArg c h).trans (hA.2 i' j))
    rw [← Set.ncard_image_of_injOn h']
    change {x | ∃ i, P i j ∧ A i j = x}.ncard ≤ d
    have hh := S.high j
    omega
  · rintro i _ ⟨x,rfl⟩ j
    rw [hgA]
    exact Or.inl (Set.mem_iUnion.mpr ⟨i,x.property⟩)
  · rintro i _ ⟨x,rfl⟩ y hy
    exact Or.inr (show S.block (c y) = S.block (g i x) by rw [hy,hd i x])

  · intro i
    change (Set.range (g i)).ncard ≤ d
    have hc : (S.D i).ncard = n - rk M (S.F i) := by
      rw [Set.ncard_def,(S.base i).encard_eq_eRank,S.qrank,ENat.toNat_coe]
    have hn : (Set.range (g i)).ncard ≤ (S.D i).ncard := by
      rw [← Set.image_univ]
      exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ,Nat.card_coe_set_eq])
    have hh := S.high i
    omega

theorem plant {α ι : Type*} [Fintype α] [Fintype ι]
    {n d a p : ℕ} {M : Matroid α} {c : α → ι}
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hc : ∀ i, M.IsBase {x | c x = i}) (S : Seeds n d a p M c) :
    Nonempty (PlantedData n d a p M c) := by
  obtain ⟨T,_⟩ := plant_with_rows hι hM hr hc S
  exact ⟨T⟩

end Rota.Girth

namespace Rota.Girth

theorem plantAssertion (α ι : Type*) [Fintype α] [Fintype ι] : PlantAssertion α ι :=
  fun _ _ _ _ _ _ _ hι hM hr hc S => plant hι hM hr hc S

end Rota.Girth
