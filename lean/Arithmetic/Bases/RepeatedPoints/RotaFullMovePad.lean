import Arithmetic.Bases.RepeatedPoints.RotaFullMoveDef
import Arithmetic.Bases.RepeatedPoints.RotaFullRectData

/-!
# Padding a block

The b actual columns occupy a subset C of the row names containing A.
Every other column is a fixed copy of an arbitrary basis. Occurrences
are tagged by their initial positions.
-/
noncomputable section
open scoped Classical
namespace Rota.Full.Move

open Set Matroid Girth Girth.Pivot Girth.Route

variable {β ι : Type*} [Fintype β] [Fintype ι] {M : Matroid β} {T : ι → Set β}
    {n d b : ℕ} {A C : Set ι} {F : Set β} {p : ι × ι → β} {Y : ι → ι → ι × ι}
    {i j k l : ι}

def board (i j : ι) : ι × ι := (i,j)

def frozen (A C : Set ι) (i j : ι) : Prop := ¬ (i ∈ A ∧ j ∈ C)

structure Pad (M : Matroid β) (T : ι → Set β) (A C : Set ι) (F : Set β)
    (p : ι × ι → β) (b : ℕ) : Prop where
  cols : C.ncard = b
  subset : A ⊆ C
  inj : ∀ i, Set.InjOn (fun j ↦ p (i,j)) C
  onto : ∀ i, (fun j ↦ p (i,j)) '' C = T i
  static : ∀ j ∈ C, Set.InjOn (fun i ↦ p (i,j)) Aᶜ
  cover : ∀ j ∈ C, M.closure (F ∪ (fun i ↦ p (i,j)) '' Aᶜ) = Set.univ
  scarce : ∀ i ∈ A, ∀ j ∈ C, 200*(T i ∩ (fun r ↦ p (r,j)) '' Aᶜ).ncard ≤ b
  base : ∀ j ∉ C, M.IsBase (Set.range (fun i ↦ p (i,j)))
  clean : ∀ j ∉ C, Function.Injective (fun i ↦ p (i,j))

lemma pad (hbn : b ≤ n) (hm : Mobile M T n d b A F)
    {X : ι → Fin b → β} (hx : Fixed M T b A F X) :
    ∃ C p, Pad M T A C F p b := by
  have ha : A.ncard ≤ b := by have := hm.few; omega
  obtain ⟨C,hAC,_,hC⟩ := Set.exists_subsuperset_card_eq (Set.subset_univ A) ha
    (by rw [Set.ncard_univ,Nat.card_eq_fintype_card,hm.rows]; exact hbn)
  obtain ⟨D,hD⟩ := M.exists_isBase
  have hd : Fintype.card ι = Fintype.card D := by
    rw [hm.rows,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    have he := (Set.toFinite D).cast_ncard_eq.trans (hD.encard_eq_eRank.trans hm.rank)
    exact_mod_cast he.symm
  let f : C ≃ Fin b := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hC])
  let g : ι ≃ D := Fintype.equivOfCardEq hd
  let p (u : ι × ι) : β := if hj : u.2 ∈ C then X u.1 (f ⟨u.2,hj⟩) else (g u.1).val
  have live (i j : ι) (hj : j ∈ C) : p (i,j) = X i (f ⟨j,hj⟩) := dif_pos hj
  have fixed (i j : ι) (hj : j ∉ C) : p (i,j) = (g i).val := dif_neg hj
  refine ⟨C,p,hC,hAC,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j hj k hk he
    change p (i,j) = p (i,k) at he
    rw [live _ _ hj,live _ _ hk] at he
    exact congrArg Subtype.val (f.injective ((hx.arranged i).1 he))
  · intro i
    rw [← (hx.arranged i).2]
    ext x
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨f ⟨j,hj⟩,(live _ _ hj).symm⟩
    rintro ⟨l,rfl⟩
    obtain ⟨j,rfl⟩ := f.surjective l
    exact ⟨j.val,j.property,live _ _ j.property⟩
  · intro j hj
    simp_rw [live _ _ hj]
    exact hx.clean _
  · intro j hj
    simp_rw [live _ _ hj]
    exact hx.cover _
  · intro i hi j hj
    simp_rw [live _ _ hj]
    exact hx.scarce _ hi _
  · intro j hj
    have he : Set.range (fun i ↦ p (i,j)) = D := by
      simp_rw [fixed _ _ hj]
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact (g i).property
      intro hx
      obtain ⟨i,hi⟩ := g.surjective ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    rw [he]; exact hD
  intro j hj i k e
  change p (i,j) = p (k,j) at e
  rw [fixed _ _ hj,fixed _ _ hj] at e
  exact g.injective (Subtype.ext e)

namespace Pad
variable (h : Pad M T A C F p b)
include h

omit [Fintype β] [Fintype ι]

lemma stat (j : ι) : Set.InjOn (fun i ↦ p (board i j)) {i | frozen A C i j} := by
  by_cases hj : j ∈ C
  · exact (h.static j hj).mono (fun _ hi ha ↦ hi ⟨ha,hj⟩)
  exact (h.clean j hj).injOn

lemma dummy (hg : M.E = Set.univ) (hj : j ∉ C) :
    (M.comap p).IsBase (col board j) := by
  have he : p '' col board j = Set.range (fun i ↦ p (i,j)) := by
    rw [col,← Set.range_comp]
    rfl
  have hc : col board j ⊆ p ⁻¹' M.E := by simp [hg]
  rw [Matroid.comap_isBase_iff]
  refine ⟨?_,?_,hc⟩
  · exact (show M.IsBase (p '' col board j) by rw [he]; exact h.base j hj).isBasis_of_subset
      (hX := Set.image_preimage_subset _ _) (Set.image_mono hc)
  rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩ heq
  exact congrArg (fun r ↦ board r j) (h.clean j hj heq)

end Pad
end Rota.Full.Move
