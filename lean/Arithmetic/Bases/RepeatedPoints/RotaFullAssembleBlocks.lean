import Arithmetic.Bases.RepeatedPoints.RotaFullFinishDef

/-! Joining independently arranged blocks, then returning from the
finite support to an arbitrary ambient matroid. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Assembly
open Set Matroid Girth

universe u v
variable {β : Type u} {ι : Type v} [Fintype ι]
    {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

private lemma base_range {f : ι → β} (hb : M.IsBase (range f))
    (hr : M.eRank = Fintype.card ι) : Function.Injective f := by
  have hu : (f '' Set.univ).ncard = (Set.univ : Set ι).ncard := by
    rw [image_univ,Set.ncard,hb.encard_eq_eRank,hr,ENat.toNat_coe,
      Set.ncard_univ,Nat.card_eq_fintype_card]
  exact fun _ _ he ↦ (Set.injOn_of_ncard_image_eq hu) (mem_univ _) (mem_univ _) he

/-- An array whose rows and columns all have full rank induces an
assignment of the original occurrences to the columns. -/
lemma of_array (Y : ι → ι → β)
    (hr : M.eRank = Fintype.card ι) (hb : ∀ i, M.IsBase (B i))
    (hrange : ∀ i, range (Y i) = B i)
    (hc : ∀ j, M.IsBase (range fun i ↦ Y i j)) : Rearrangement M B := by
  have hr' (i) : Function.Injective (Y i) :=
    base_range (M := M) (by rw [hrange]; exact hb i) hr
  have hpoint (x : Labels B) : ∃ j, Y x.1 j = point x := by
    change point x ∈ range (Y x.1)
    rw [hrange]
    exact x.2.property
  choose b he using hpoint
  refine ⟨b,?_,?_,?_⟩
  · intro j x hx y hy hxy
    apply point_inj_row B y.1 hxy rfl
    rw [← he x,← he y,show b x = j from hx,show b y = j from hy,hxy]
  · intro j x hx y hy hp
    apply point_inj_row B y.1 _ rfl hp
    apply base_range (hc j) hr
    rw [← he x,← he y,show b x = j from hx,show b y = j from hy] at hp
    exact hp
  · intro j
    have he' : point '' fiber b j = range (fun i ↦ Y i j) := by
      ext p
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.1,(show b x = j from hx) ▸ he x⟩
      · rintro ⟨i,rfl⟩
        let x : Labels B := ⟨i,Y i j,by rw [← hrange]; exact mem_range_self j⟩
        exact ⟨x,hr' i (he x),rfl⟩
    rw [he']
    exact hc j

lemma from_blocks [Fintype β]
    (blocks : BlocksAssertion β ι) (frame : FrameAssertion β ι)
    (mobile : MoveAssertion β ι) (X : Config M B n d L h k m) : Rearrangement M B := by
  obtain ⟨T,hT,hsp⟩ := blocks X
  have hs (s : Block L h) : ∃ Y : ι → Fin (X.size s) → β,
      Arranged (T s) Y ∧ ∀ j, M.IsBase (range fun i ↦ Y i j) := by
    obtain ⟨fr,mo⟩ := hT.2.2 s
    obtain ⟨A,hA⟩ := frame _ _ _ _ _ _ _ _ _ _ fr
    exact mobile _ _ _ _ _ _ _ _ fr.width mo (hsp s) hA
  choose Y ha hc using hs
  have he : Fintype.card ι = Fintype.card (Σ s, Fin (X.size s)) := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact X.input.rows.trans X.groups.total.symm
  let e := Fintype.equivOfCardEq he
  let P (i j : ι) := Y (e j).1 i (e j).2
  have hrow (i : ι) : range (P i) = B i := by
    ext p
    rw [hT.1]
    constructor
    · rintro ⟨j,rfl⟩
      refine ⟨(e j).1,?_⟩
      rw [← (ha _ i).2]
      exact mem_range_self _
    · rintro ⟨s,hp⟩
      rw [← (ha s i).2] at hp
      obtain ⟨j,rfl⟩ := hp
      exact ⟨e.symm ⟨s,j⟩,congrArg (fun z : Σ u, Fin (X.size u) ↦ Y z.1 i z.2)
        (e.apply_symm_apply ⟨s,j⟩)⟩
  have hr : M.eRank = Fintype.card ι := by rw [X.input.rows,X.rank]
  exact of_array P hr X.basis hrow (fun j ↦ hc (e j).1 (e j).2)

lemma far [Fintype β] (groups : GroupsAssertion β ι) (flats : FlatsAssertion β ι)
    (blocks : BlocksAssertion β ι) (frame : FrameAssertion β ι)
    (mobile : MoveAssertion β ι) (P : Params n d L h k m) (H : Inputs B n)
    (hM : M.E = Set.univ) (hr : M.eRank = n) (hB : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n d) : Rearrangement M B := by
  obtain ⟨size,buffer,active,old,gr⟩ := groups B n d L h k m P H
  obtain ⟨A,F,W,D,gap,fl⟩ := flats M B n d L h k m P H hM hr hg hB
    size buffer active old gr
  exact from_blocks blocks frame mobile
    ⟨P,H,hM,hr,hg,hB,size,buffer,active,old,gr,A,F,W,D,gap,fl⟩

/-- Passing to the union of the input bases preserves the universe level
and allows all combinatorial assertions to be kept finite. -/
lemma on_support [Nonempty ι]
    (M : Matroid β) (B : ι → Set β) (n d : ℕ)
    (hr : M.eRank = n) (hb : ∀ i, M.IsBase (B i))
    (hg : ∀ X ⊆ ⋃ i, B i, X.ncard ≤ n-d → M.Indep X)
    (solve : ∀ (γ : Type u) [Fintype γ] (N : Matroid γ) (T : ι → Set γ),
        N.E = Set.univ → N.eRank = n → (∀ i, N.IsBase (T i)) →
        (∀ p, ∃ i, p ∈ T i) → HighGirth N n d → Rearrangement N T) :
    Rearrangement M B := by
  let S := ⋃ i, B i
  let f : S → β := Subtype.val
  let T (i : ι) := f ⁻¹' B i
  have hfin (i : ι) : (B i).Finite :=
    Set.finite_of_encard_eq_coe ((hb i).encard_eq_eRank.trans hr)
  letI : Fintype S := (Set.finite_iUnion hfin).fintype
  have hs (x : S) : f x ∈ M.E := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp x.property
    exact (hb i).subset_ground hi
  have he : (M.comap f).E = Set.univ := eq_univ_of_forall hs
  have ht (i : ι) : f '' T i = B i := by
    ext x
    exact ⟨fun ⟨_,ht,he⟩ ↦ he ▸ ht,fun hx ↦ ⟨⟨x,Set.mem_iUnion.mpr ⟨i,hx⟩⟩,hx,rfl⟩⟩
  have ft : Function.Injective f := Subtype.val_injective
  have htbase (i : ι) : (M.comap f).IsBase (T i) := by
    rw [Matroid.comap_isBase_iff,ht]
    refine ⟨(hb i).isBasis_of_subset (hX := Set.image_preimage_subset _ _) ?_,
      ft.injOn,fun x _ ↦ hs x⟩
    rw [← ht i]
    exact Set.image_mono (fun x _ ↦ hs x)
  have hr' : (M.comap f).eRank = n := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [← (htbase i).encard_eq_eRank,← (ft.injOn (s := T i)).encard_image,
      ht,(hb i).encard_eq_eRank,hr]
  have hg' : HighGirth (M.comap f) n d := by
    intro X hx
    exact Matroid.comap_indep_iff.mpr
      ⟨hg (f '' X) (by rintro _ ⟨y,_,rfl⟩; exact y.property)
        (by rwa [Set.ncard_image_of_injective _ ft]),ft.injOn⟩
  obtain ⟨w,hw,hp,hq⟩ := solve S (M.comap f) T he hr' htbase
    (fun z ↦ by obtain ⟨i,hi⟩ := Set.mem_iUnion.mp z.property; exact ⟨i,hi⟩) hg'
  let lift (x : Labels B) : Labels T :=
    ⟨x.1,⟨x.2.1,Set.mem_iUnion.mpr ⟨x.1,x.2.property⟩⟩,x.2.property⟩
  have hl : Function.Injective lift := by
    intro x y hxy
    have he := congrArg (Sigma.fst : Labels T → ι) hxy
    have hp := congrArg (f ∘ (point : Labels T → S)) hxy
    exact point_inj_row B y.1 he rfl hp
  have hu : Function.Surjective lift := by
    rintro ⟨i,z,hz⟩
    exact ⟨⟨i,f z,hz⟩,rfl⟩
  refine ⟨w ∘ lift,?_,?_,?_⟩
  · exact fun j _ hx _ hy he ↦ hl (hw j hx hy he)
  · exact fun j _ hx _ hy he ↦ hl (hp j hx hy (ft he))
  · intro j
    have hq' := (Matroid.comap_isBase_iff.mp (hq j)).1
    have hsub : B j ⊆ f '' (f ⁻¹' M.E) := by rw [← ht]; exact Set.image_mono (fun x _ ↦ hs x)
    have ht' : M.IsBase (f '' (point '' fiber w j)) :=
      hq'.isBase_of_isBase_subset (hb j) hsub
    have hi : point '' fiber (w ∘ lift) j = f '' (point '' fiber w j) := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨_,⟨lift x,hx,rfl⟩,rfl⟩
      · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
        obtain ⟨x,rfl⟩ := hu y
        exact ⟨x,hy,rfl⟩
    rw [hi]
    exact ht'

end Rota.Full.Assembly
