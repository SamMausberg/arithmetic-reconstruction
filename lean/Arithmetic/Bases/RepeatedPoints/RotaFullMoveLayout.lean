import Arithmetic.Bases.RepeatedPoints.RotaFullMovePad

/-! The row sets and frequency bounds persist under all permitted moves. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Move

open Set Matroid Girth Girth.Pivot Girth.Route

variable {β ι : Type*} [Fintype β] [Fintype ι] {M : Matroid β} {T : ι → Set β}
    {n d b : ℕ} {A C : Set ι} {F : Set β} {p : ι × ι → β} {Y : ι → ι → ι × ι}
    {i j k l : ι}

omit [Fintype β] [Fintype ι] in
lemma slot (hY : Layout Prod.fst Y) (hf : fixes board (frozen A C) Y) (i j : ι) :
    ∃ k, Y i j = (i,k) ∧ (k ∈ C ↔ j ∈ C) := by
  by_cases hj : j ∈ C
  · let k := (Y i j).2
    have he : Y i j = (i,k) := Prod.ext (hY.2 i j) rfl
    refine ⟨k,he,fun _ ↦ hj,fun _ ↦ ?_⟩
    by_contra hk
    have he' : Y i k = (i,k) := hf _ _ (fun h ↦ hk h.2)
    have hkj : k = j := congrArg Prod.snd
      (hY.1.1 (a₁ := (i,k)) (a₂ := (i,j)) (he'.trans he.symm))
    exact hk (hkj ▸ hj)
  exact ⟨j,hf _ _ (fun h ↦ hj h.2),Iff.rfl⟩

omit [Fintype β] [Fintype ι] in
lemma live (hY : Layout Prod.fst Y) (hf : fixes board (frozen A C) Y) (i j : ι) :
    Y i j ∈ A ×ˢ C ↔ i ∈ A ∧ j ∈ C := by
  obtain ⟨k,he,hk⟩ := slot hY hf i j
  rw [he]
  exact and_congr Iff.rfl hk

namespace Pad
variable (h : Pad M T A C F p b)
include h

omit [Fintype β] [Fintype ι] in
lemma row_inj (hY : Layout Prod.fst Y) (hf : fixes board (frozen A C) Y)
    (i : ι) : Set.InjOn (fun j ↦ p (Y i j)) C := by
  intro j hj l hl he
  obtain ⟨k,hk,hk'⟩ := slot hY hf i j
  obtain ⟨m,hm,hm'⟩ := slot hY hf i l
  change p (Y i j) = p (Y i l) at he
  rw [hk,hm] at he
  have hkm := h.inj i (hk'.mpr hj) (hm'.mpr hl) he
  have hsame : Y i j = Y i l := by rw [hk,hm,hkm]
  exact congrArg Prod.snd (hY.1.1 (a₁ := (i,j)) (a₂ := (i,l)) hsame)

omit [Fintype β] [Fintype ι] in
lemma row_mem (hY : Layout Prod.fst Y) (hf : fixes board (frozen A C) Y)
    (i : ι) (hj : j ∈ C) : p (Y i j) ∈ T i := by
  obtain ⟨k,he,hk⟩ := slot hY hf i j
  rw [he,← h.onto]
  exact ⟨k,hk.mpr hj,rfl⟩

omit [Fintype ι] in
lemma row_image (hY : Layout Prod.fst Y) (hf : fixes board (frozen A C) Y)
    (i : ι) : (fun j ↦ p (Y i j)) '' C = T i := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨j,hj,rfl⟩
    exact h.row_mem hY hf i hj
  rw [Set.ncard_image_of_injOn (h.row_inj hY hf i),← h.onto,Set.ncard_image_of_injOn (h.inj i)]

omit [Fintype β] in
lemma clash (hm : Mobile M T n d b A F) (hY : Layout Prod.fst Y)
    (hf : fixes board (frozen A C) Y) (hi : i ∈ A) (hj : j ∈ C) :
    {l ∈ C | p (Y i j) ∈ seen p Y l}.ncard ≤ b/100 := by
  let x := p (Y i j)
  let S := {l ∈ C | x ∈ seen p Y l}
  have hp : ∀ l ∈ S, ∃ r, p (Y r l) = x := fun _ hl ↦ hl.2
  letI : Nonempty ι := ⟨i⟩
  choose! f he using hp
  have hinj : Set.InjOn f S := by
    intro l hl k hk e
    have hx : p (Y (f l) k) = x := by rw [e]; exact he k hk
    exact h.row_inj hY hf (f l) hl.1 hk.1 ((he l hl).trans hx.symm)
  have hmap : Set.MapsTo f S {r | x ∈ T r} := by
    intro l hl
    change x ∈ T (f l)
    exact (he l hl) ▸ h.row_mem hY hf (f l) hl.1
  have hbound : S.ncard ≤ freq T x := Set.ncard_le_ncard_of_injOn f hmap hinj
  have hlight : 10^6*freq T x ≤ b := hm.active i hi (h.row_mem hY hf i hj)
  change S.ncard ≤ b/100
  omega

lemma hit (hm : Mobile M T n d b A F) (hY : Layout Prod.fst Y)
    (hf : fixes board (frozen A C) Y) (hi : i ∈ A) (hj : j ∈ C) :
    {l ∈ C | p (Y i l) ∈ seen p Y j}.ncard ≤ b/100 := by
  let S := {l ∈ C | p (Y i l) ∈ seen p Y j}
  let D := T i ∩ (fun r ↦ p (r,j)) '' Aᶜ
  let U := (fun r ↦ p (Y r j)) '' A
  have hmap : Set.MapsTo (fun l ↦ p (Y i l)) S (D ∪ U) := by
    intro l hl
    obtain ⟨r,hr⟩ := hl.2
    by_cases ha : r ∈ A
    · exact Or.inr ⟨r,ha,hr⟩
    have he : Y r j = (r,j) := hf _ _ (fun h ↦ ha h.1)
    exact Or.inl ⟨h.row_mem hY hf i hl.1,r,ha,(congrArg p he).symm.trans hr⟩
  have hle := (Set.ncard_le_ncard_of_injOn _ hmap ((h.row_inj hY hf i).mono
    (show S ⊆ C from fun _ hl ↦ hl.1))).trans
      (union_bound (le_refl D.ncard) (show U.ncard ≤ A.ncard from Set.ncard_image_le))
  have hd : 200*D.ncard ≤ b := h.scarce i hi j hj
  have := hm.few
  change S.ncard ≤ b/100
  omega

end Pad
end Rota.Full.Move
