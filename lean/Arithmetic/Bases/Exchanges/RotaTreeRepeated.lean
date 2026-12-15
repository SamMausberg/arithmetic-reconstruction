import Arithmetic.Bases.Exchanges.RotaTreeProtected
import Arithmetic.Bases.Exchanges.RotaTreeAllocation
import Arithmetic.Bases.Exchanges.RotaTreeSolve
import Arithmetic.Bases.Arrays.RotaRegularMatch
import Arithmetic.Bases.Arrays.RotaZero

/-!
# Linear deficit with exceptional labels and overlapping input bases

For the disjoint version one may designate a small set in each row whose
union contains every short circuit. For arbitrary input bases it suffices
to mark every repeated point and every point of every short circuit in
their union, with the same per-row budget. Multiplicity has no separate
upper bound.
-/

noncomputable section
namespace Rota.Girth
open Set Matroid Pivot

variable {α β ι : Type*} {n d : ℕ}

theorem ShortCover.solve [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι} {W : Set α}
    (hW : ShortCover M c W n d)
    (hbig : 100000*d ≤ n) (hι : Fintype.card ι = n)
    (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hc : ∀ i, M.IsBase {x | c x = i}) : Solved M c := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · refine zero_deficit hι hM hr ?_ hc
    intro X hx
    by_contra hn
    obtain ⟨C,hsub,hC⟩ := (Matroid.dep_iff.mpr
      ⟨hn,show X ⊆ M.E by simp [hM]⟩).exists_isCircuit_subset
    obtain ⟨x,hxC⟩ := hC.nonempty
    have hw : x ∈ W ∩ {z | c z = c x} :=
      ⟨hW.covers C hC ((Set.ncard_le_ncard hsub).trans hx) hxC,rfl⟩
    rw [(Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero (hW.bound (c x)))] at hw
    exact hw
  have hb (i : ι) : (Regular.part Set.univ c i).ncard = n := by
    simpa only [Regular.part,Set.mem_univ,true_and] using base_sizes hM hr (hc i)
  have hα : Fintype.card α = n^2 := by
    simpa only [Set.ncard_univ,Nat.card_eq_fintype_card,hι,sq] using Regular.total hb
  obtain ⟨A,P,hA,hp⟩ := hW.planting hd hbig hι hα hM hr hc
  exact solve_planting (allocation ι) hA hp

theorem Solved.packing {M : Matroid α} {c : α → ι} (h : Solved M c) : RainbowPacking M c := by
  obtain ⟨A,hA,hB⟩ := h
  let e := Equiv.ofBijective _ hA.1
  let b : α → ι := fun x ↦ (e.symm x).2
  have hb (i j : ι) : b (A i j) = j := congrArg Prod.snd (e.symm_apply_apply (i,j))
  refine ⟨b,?_,?_⟩
  · intro j
    have he : fiber b j = Set.range fun i ↦ A i j := by
      ext x
      constructor
      · intro hx
        obtain ⟨⟨k,l⟩,rfl⟩ := hA.1.2 x
        have hlj : l = j := (hb k l).symm.trans hx
        exact ⟨k,hlj ▸ rfl⟩
      · rintro ⟨i,rfl⟩
        exact hb i j
    rw [he]
    exact hB j
  · intro x y he hc
    obtain ⟨⟨i,j⟩,rfl⟩ := hA.1.2 x
    obtain ⟨⟨k,l⟩,rfl⟩ := hA.1.2 y
    have hi := (hA.2 i j).symm.trans (hc.trans (hA.2 k l))
    have hj := (hb i j).symm.trans (he.trans (hb k l))
    rw [hi,hj]

variable {M : Matroid β} {B : ι → Set β} {W : Set β}

private theorem lift_short [Fintype (Labels B)] (hB : ∀ i, M.IsBase (B i))
    (hrep : ∀ i j, i ≠ j → B i ∩ B j ⊆ W)
    (hsmall : ∀ C ⊆ ⋃ i, B i, M.IsCircuit C → C.ncard ≤ n-d → C ⊆ W)
    (hbound : ∀ i, (W ∩ B i).ncard ≤ d) :
    ShortCover (M.comap point) (Sigma.fst : Labels B → ι) (point ⁻¹' W) n d := by
  refine ⟨?_,?_⟩
  · intro C hC hs x hx
    change point x ∈ W
    by_contra hn
    have huniq (y : Labels B) (he : point y = point x) : y = x := by
      by_cases hi : y.1 = x.1
      · exact point_inj_row B x.1 hi rfl he
      exact (hn (hrep _ _ hi ⟨he ▸ y.2.property,x.2.property⟩)).elim
    have ht := Matroid.comap_indep_iff.mp (hC.diff_singleton_indep hx)
    have hinj : Set.InjOn point C := by
      intro y hy z hz he
      by_cases hyx : y = x
      · exact hyx.trans (huniq z (he.symm.trans (congrArg point hyx))).symm
      by_cases hzx : z = x
      · exact (huniq y (he.trans (congrArg point hzx))).trans hzx.symm
      exact ht.2 ⟨hy,hyx⟩ ⟨hz,hzx⟩ he
    have hd : M.Dep (point '' C) := by
      refine Matroid.dep_iff.mpr ⟨fun hi ↦ hC.not_indep
        (Matroid.comap_indep_iff.mpr ⟨hi,hinj⟩),?_⟩
      rintro _ ⟨y,_,rfl⟩
      exact (hB y.1).subset_ground y.2.property
    obtain ⟨D,hD,hdep⟩ := hd.exists_isCircuit_subset
    have hcontain : D ⊆ ⋃ i, B i := by
      intro z hz
      obtain ⟨y,_,rfl⟩ := hD hz
      exact Set.mem_iUnion.mpr ⟨y.1,y.2.property⟩
    have hsize : D.ncard ≤ n-d :=
      (Set.ncard_le_ncard hD).trans (le_trans Set.ncard_image_le hs)
    apply hdep.not_indep
    apply ht.1.subset
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hD hz
    refine ⟨y,⟨hy,?_⟩,rfl⟩
    intro hxy
    exact hn ((show y = x from hxy) ▸ hsmall D hcontain hdep hsize hz)
  · intro i
    let T := (point (B := B) ⁻¹' W) ∩ fiber Sigma.fst i
    have hi : Set.InjOn point T := (point_inj_row B i).mono Set.inter_subset_right
    change T.ncard ≤ d
    rw [← Set.ncard_image_of_injOn hi]
    have hf : (B i).Finite := by
      rw [← row_image B i]
      exact (Set.toFinite _).image _
    refine (Set.ncard_le_ncard ?_ (hf.subset Set.inter_subset_right)).trans (hbound i)
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨hy.1, (show y.1 = i from hy.2) ▸ y.2.property⟩

/-- A single per-row quota may be shared between repeated points and
points belonging to small circuits in the input union. -/
theorem marked_rearrangement [Fintype ι] (hbig : 100000*d ≤ n)
    (hι : Fintype.card ι = n) (hr : M.eRank = n) (hB : ∀ i, M.IsBase (B i))
    (hrep : ∀ i j, i ≠ j → B i ∩ B j ⊆ W)
    (hsmall : ∀ C ⊆ ⋃ i, B i, M.IsCircuit C → C.ncard ≤ n-d → C ⊆ W)
    (hbound : ∀ i, (W ∩ B i).ncard ≤ d) : Rearrangement M B := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact ⟨Sigma.fst,fun i ↦ isEmptyElim i,fun i ↦ isEmptyElim i,fun i ↦ isEmptyElim i⟩
  | inr h =>
    have hf (i : ι) : (B i).Finite := Set.encard_ne_top_iff.mp
      (by rw [(hB i).encard_eq_eRank,hr]; simp)
    letI (i : ι) := (hf i).fintype
    have hw := lift_short hB hrep hsmall hbound
    have hM : (M.comap (point (B := B))).E = Set.univ := by
      ext x
      exact iff_of_true ((hB x.1).subset_ground x.2.property) (Set.mem_univ _)
    have hr' : rk (M.comap (point (B := B))) Set.univ = n := by
      rw [rk,← hM,Matroid.eRk_ground,lift_rank hB,hr,ENat.toNat_coe]
    exact descend_rows hB (hw.solve hbig hι hM hr' (lift_rows hB)).packing

/-- Overlapping input bases, with a bound on how many points of each row
also occur in at least one other row. -/
theorem repeated_girth [Fintype ι] (M : Matroid β) (B : ι → Set β)
    (hbig : 100000*d ≤ n) (hι : Fintype.card ι = n)
    (hr : M.eRank = n) (hB : ∀ i, M.IsBase (B i))
    (hg : ∀ X ⊆ ⋃ i, B i, X.ncard ≤ n-d → M.Indep X)
    (hrep : ∀ i, {x ∈ B i | ∃ j, j ≠ i ∧ x ∈ B j}.ncard ≤ d) :
    Rearrangement M B := by
  let W := {x | ∃ i j, i ≠ j ∧ x ∈ B i ∧ x ∈ B j}
  apply marked_rearrangement (W := W) hbig hι hr hB
  · intro i j hij x hx
    exact ⟨i,j,hij,hx⟩
  · intro C hC hc hs
    exact (hc.not_indep (hg _ hC hs)).elim
  · intro i
    have hf : (B i).Finite := Set.encard_ne_top_iff.mp
      (by rw [(hB i).encard_eq_eRank,hr]; simp)
    refine (Set.ncard_le_ncard ?_ (hf.subset (fun _ hx ↦ hx.1))).trans (hrep i)
    rintro x ⟨⟨j,k,hjk,hj,hk⟩,hi⟩
    by_cases hji : j = i
    · exact ⟨hi,k,hji ▸ hjk.symm,hk⟩
    exact ⟨hi,j,hji,hj⟩

end Rota.Girth
