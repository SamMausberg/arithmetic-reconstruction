import Arithmetic.Bases.Prefix.DeltaOmitGrow
import Arithmetic.Bases.Prefix.DeltaAvoid
import Arithmetic.Bases.Arrays.RotaEquitable

/-!
# An arrangement accepting every possible last set

Given n−1 arbitrary sets of size n, place each set once along its row so
that entries in each column are distinct. The same placement admits every
possible final set of size n. In particular this proves a universal last
row theorem for uniform matroids with arbitrary overlaps.
-/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave
namespace Rota.Delta.Omit

variable {α ι : Type*} {n : ℕ} {B : ι → Set α} {A A' : ι → Fin n → α}
    {I P Q J : Set (Fin n)} {D D' : Set ι} {j l k : Fin n} {i : ι}
    {S T F G : Set α} {x y : α}

lemma Good.complete {V : Fin n → Set α} (hn : 0 < n) (hv : Normal V) (h : Good V univ)
    (hS : S.ncard = n) :
    ∃ y : Fin n → α, BijOn y univ S ∧ ∀ j, y j ∉ V j := by
  have hs := finite_of_ncard_ne_zero (hS.trans_ne hn.ne')
  letI : Finite S := finite_coe_iff.mpr hs
  letI : Nonempty S := (nonempty_of_ncard_ne_zero (hS.trans_ne hn.ne')).to_subtype
  let e : S → α := Subtype.val
  have he : BijOn e univ S :=
    ⟨fun y _ ↦ y.property,Subtype.val_injective.injOn,fun a ha ↦ ⟨⟨a,ha⟩,mem_univ _,rfl⟩⟩
  have hc : (univ : Set S).ncard = n := (ncard_image_of_injOn he.injOn).symm.trans (by rw [he.image_eq,hS])
  let D := fun j ↦ e ⁻¹' V j
  have hh : ∀ I ⊆ (univ : Set (Fin n)), ∀ T ⊆ (univ : Set S),
      (∀ j ∈ I, T ⊆ D j) → T.ncard + I.ncard ≤ (univ : Set S).ncard := by
    intro I hi T ht hs
    by_cases hn : I.Nonempty
    · have hu : e '' T ⊆ core V I := by
        rintro _ ⟨y,hy,rfl⟩ j hj
        exact hs j hj hy
      rw [hc,← ncard_image_of_injective _ (show Injective e from Subtype.val_injective)]
      exact (Nat.add_le_add_right (ncard_le_ncard hu (hv.finite hn)) _).trans (h _ hi hn)
    rw [not_nonempty_iff_eq_empty.mp hn,ncard_empty,add_zero]
    exact ncard_le_ncard ht
  obtain ⟨y,hy,hc'⟩ := avoid_rectangle (by rw [hc,ncard_univ,Nat.card_fin]) hh
  exact ⟨e ∘ y,he.comp hy,fun j ↦ hc' _ (mem_univ j)⟩

variable [Fintype ι]

lemma start (hr : Fintype.card ι + 1 = n) (hb : ∀ i, (B i).ncard = n) :
    ∃ A : ι → Fin n → α, Proper B A := by
  have hn : 0 < n := by omega
  have hrow (i : ι) : ∃ b : Fin n → α, BijOn b univ (B i) := by
    have hh := (hb i).trans_ne hn.ne'
    letI : Nonempty α := ⟨(nonempty_of_ncard_ne_zero hh).choose⟩
    apply (Set.toFinite univ).exists_bijOn_of_encard_eq
    rw [← (Set.toFinite _).cast_ncard_eq,← (finite_of_ncard_ne_zero hh).cast_ncard_eq,
      ncard_univ,Nat.card_fin,hb]
  choose b h using hrow
  let value : ι × Fin n → α := fun u ↦ b u.1 u.2
  let label : ι × Fin n → range value := rangeFactorization value
  letI : Finite (range value) := finite_coe_iff.mpr (finite_range _)
  let row : ι × Fin n → ι := Prod.fst
  let block := fun _ : ι × Fin n ↦ ()
  have h₁ (i : ι) : {u | row u = i}.ncard = n := by
    have he : {u | row u = i} = ({i} ×ˢ univ : Set (ι × Fin n)) := by
      ext; simp [row]
    rw [he,ncard_prod,ncard_singleton,ncard_univ,Nat.card_fin,one_mul]
  have h₂ (g : Unit) : {u | block u = g}.ncard = n * Fintype.card ι := by
    cases g
    simp [block,Nat.card_eq_fintype_card,mul_comm]
  have h₃ (g : Unit) (x : range value) : {u | block u = g ∧ label u = x}.ncard ≤ n := by
    refine (ncard_le_ncard_of_injOn (t:=(univ : Set ι)) row (fun _ _ ↦ mem_univ _) ?_).trans ?_
    · rintro ⟨i,j⟩ hj ⟨l,k⟩ hk he
      change i = l at he
      subst l
      exact Prod.ext rfl ((h i).injOn (mem_univ _) (mem_univ _)
        (congrArg Subtype.val (hj.2.trans hk.2.symm)))
    rw [ncard_univ,Nat.card_eq_fintype_card]
    omega
  obtain ⟨c,hb',_,hi⟩ := Rota.equitable row block label n (fun _ ↦ Fintype.card ι) h₁ h₂ h₃
  have hp (i : ι) (j : Fin n) : ∃ l, c (i,l) = j := by
    obtain ⟨⟨r,l⟩,he,hc⟩ := (hb' i).surjOn (mem_univ j)
    change r = i at he
    subst r
    exact ⟨l,hc⟩
  choose p hp using hp
  let A := fun i ↦ b i ∘ p i
  refine ⟨A,?_,?_⟩
  · intro i
    have hh : Injective (p i) := fun j k he ↦ (hp i j).symm.trans
      ((congrArg (fun l ↦ c (i,l)) he).trans (hp i k))
    have ht := hh.injOn (s:=univ) |>.bijOn_image
    rw [eq_of_subset_of_ncard_le (subset_univ _) (ncard_image_of_injective _ hh).ge] at ht
    exact (h i).comp ht
  intro j i r he
  have hx : label (i,p i j) = label (r,p r j) := Subtype.ext he
  have hu : (i,p i j) = (r,p r j) := hi () (label (r,p r j)) ⟨rfl,hx⟩ ⟨rfl,rfl⟩
    ((hp i j).trans (hp r j).symm)
  exact congrArg Prod.fst hu

theorem universal (hr : Fintype.card ι + 1 = n) (hb : ∀ i, (B i).ncard = n) :
    ∃ A : ι → Fin n → α, Proper B A ∧
      ∀ S : Set α, S.ncard = n → ∃ y : Fin n → α, BijOn y univ S ∧
        ∀ j, y j ∉ column A j := by
  obtain ⟨A,hA⟩ := start hr hb
  obtain ⟨A',hA',h⟩ := improve hr hA
  exact ⟨A',hA',fun _ ↦ h.complete (by omega) (normal hr hA')⟩

theorem uniform_last {M : Matroid α} (hn : M.eRank = ↑n)
    (hu : ∀ S ⊆ M.E, S.encard = ↑n → M.IsBase S)
    (hr : Fintype.card ι + 1 = n) (hb : ∀ i, M.IsBase (B i)) :
    ∃ A : ι → Fin n → α, (∀ i, BijOn (A i) univ (B i)) ∧
      ∀ Y, M.IsBase Y → ∃ y : Fin n → α, BijOn y univ Y ∧
        ∀ j, M.IsBase (insert (y j) (column A j)) := by
  have hcard {S : Set α} (hS : M.IsBase S) : S.ncard = n := by
    rw [Set.ncard,hS.encard_eq_eRank,hn,ENat.toNat_coe]
  obtain ⟨A,hA,h⟩ := universal hr (fun i ↦ hcard (hb i))
  refine ⟨A,hA.row,?_⟩
  intro Y hY
  obtain ⟨y,hy,hc⟩ := h Y (hcard hY)
  refine ⟨y,hy,?_⟩
  intro j
  have ht := normal hr hA j
  refine hu _ (insert_subset (hY.subset_ground (hy.mapsTo (mem_univ _))) ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact (hb i).subset_ground (hA.mem i j)
  rw [← (ht.1.insert _).cast_ncard_eq,ncard_insert_of_notMem (hc j) ht.1,ht.2]

end Rota.Delta.Omit
