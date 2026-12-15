import Arithmetic.Bases.Prefix.DeltaOrient
import Arithmetic.Bases.Prefix.DeltaSupport

/-! Prescribed omissions, with arbitrary ground and column types. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α ι : Type*} [Finite ι] {B X Y : Set α} {T : ι → Set α}
  {M : Matroid α}

theorem Rank.finish_columns [Finite α] [Nonempty ι] {R : Rank α}
    (hB : R.Base B) (hX : R.Base X) (hY : R.Base Y)
    (hs : ∀ i, T i ⊆ B) (hc : ∀ i, (T i).ncard + 2 = R univ)
    (hv : ∀ b ∈ B, {i | b ∉ T i}.ncard = 2) :
    ∃ x y : ι → α, BijOn x univ X ∧ BijOn y univ Y ∧
      ∀ i, R.Base (T i ∪ {x i,y i}) := by
  let D (i : ι) := B \ T i
  have hd (i : ι) : (D i).ncard = 2 := by
    have hh := ncard_diff_add_ncard_of_subset (hs i)
    rw [R.base_ncard hB,← hc i] at hh
    unfold D
    omega
  have hm (b : α) (hb : b ∈ B) : {i | b ∈ D i}.ncard = 2 := by
    simpa [D,hb] using hv b hb
  obtain ⟨t,σ,ht,hp,hne,he⟩ := orient_omissions (fun i ↦ diff_subset) hd hm
  obtain ⟨x,y,hx,hy,hh⟩ := finish_perm hB hX hY hp hne
  refine ⟨x ∘ t,y ∘ t,hx.comp ht,hy.comp ht,?_⟩
  intro i
  have he' : cut B σ (t i) = T i := by
    rw [cut,← he]
    exact diff_diff_cancel_left (hs i)
  have hu := hh (t i) (ht.mapsTo (mem_univ _))
  rw [he'] at hu
  apply R.base_of_span hu
  apply le_trans (ncard_union_le _ _)
  have hl := ncard_insert_le (x (t i)) {y (t i)}
  rw [ncard_singleton] at hl
  rw [← hc i]
  exact Nat.add_le_add_left hl _

/-- A prescribed collection of columns, each missing two points of a
    common basis, with every point missing twice. Both new rows are
    arbitrary bases. The original columns remain unchanged. -/
theorem prescribed_gaps (hn : 2 ≤ Nat.card ι) (hr : M.eRank = ↑(Nat.card ι))
    (hB : M.IsBase B) (hX : M.IsBase X) (hY : M.IsBase Y)
    (hs : ∀ i, T i ⊆ B) (hc : ∀ i, (T i).ncard + 2 = Nat.card ι)
    (hv : ∀ b ∈ B, {i | b ∉ T i}.ncard = 2) :
    ∃ x y : ι → α, BijOn x univ X ∧ BijOn y univ Y ∧
      ∀ i, M.IsBase (T i ∪ {x i,y i}) := by
  letI : Nonempty ι := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card ι)).1
  let U := B ∪ X ∪ Y
  have hf {A : Set α} (hA : M.IsBase A) : A.Finite := by
    rw [← encard_lt_top_iff,hA.encard_eq_eRank,hr]
    exact ENat.coe_lt_top _
  letI : Finite U := finite_coe_iff.mpr (((hf hB).union (hf hX)).union (hf hY))
  have hb : B ⊆ U := subset_union_left.trans subset_union_left
  have hx : X ⊆ U := subset_union_right.trans subset_union_left
  have hy : Y ⊆ U := subset_union_right
  have hu : M.eRk U = M.eRank :=
    (M.eRk_le_eRank _).antisymm (hB.eRk_eq_eRank.ge.trans (M.eRk_mono hb))
  let f : U → α := Subtype.val
  let R := Rank.supported M U
  have he {A : Set α} (ha : A ⊆ U) : f '' (f ⁻¹' A) = A :=
    image_preimage_eq_of_subset (by rw [show range f = U from Subtype.range_val]; exact ha)
  have hbij {A : Set α} (ha : A ⊆ U) : BijOn f (f ⁻¹' A) A := by
    have hh := (show Injective f from Subtype.val_injective).injOn (s := f ⁻¹' A)
    have hh' := hh.bijOn_image
    rwa [he ha] at hh'
  have hbase {A : Set α} (ha : A ⊆ U) (hA : M.IsBase A) : R.Base (f ⁻¹' A) :=
    (Rank.supported_base hu _).mpr (by change M.IsBase (f '' (f ⁻¹' A)); rw [he ha]; exact hA)
  have htotal : R univ = Nat.card ι := ENat.coe_inj.mp ((Rank.supported_univ hu).trans hr)
  have hc' (i : ι) : (f ⁻¹' T i).ncard + 2 = R univ := by
    rw [ncard_of_bijOn (hbij ((hs i).trans hb)),htotal,hc]
  obtain ⟨x,y,hx',hy',h⟩ := Rank.finish_columns (hbase hb hB) (hbase hx hX) (hbase hy hY)
    (fun i ↦ preimage_mono (hs i)) hc' (fun b h ↦ hv b.val h)
  refine ⟨f ∘ x,f ∘ y,(hbij hx).comp hx',(hbij hy).comp hy',?_⟩
  intro i
  have hh := (Rank.supported_base hu _).mp (h i)
  change M.IsBase (f '' ((f ⁻¹' T i) ∪ {x i,y i})) at hh
  rw [image_union,image_pair,he ((hs i).trans hb)] at hh
  exact hh

end Rota.Delta
