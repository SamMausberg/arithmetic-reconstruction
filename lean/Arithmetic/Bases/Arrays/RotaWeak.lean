import Arithmetic.Bases.Exceptional.RotaSmall

/-!
# Transport along a map that can only decrease ranks

A solution in an auxiliary matroid lifts to the original rows if the
images are bases, the ranks agree, and the map never raises set ranks.
-/
noncomputable section
namespace Rota
open Matroid Set
open scoped Classical
variable {β γ ι : Type*} {M : Matroid β} {N : Matroid γ} {B : ι → Set β}
  {p : β → γ} {n : ℕ}

def DoesNotRaise (M : Matroid β) (N : Matroid γ) (p : β → γ) (S : Set β) : Prop :=
  ∀ A ⊆ S, N.eRk (p '' A) ≤ M.eRk A

lemma base_of_full {A : Set β} (hr : M.eRank = n) (ha : M.eRank ≤ M.eRk A)
    (hc : A.encard ≤ M.eRank) : M.IsBase A := by
  have hf : A.Finite := Set.encard_ne_top_iff.mp
    (ne_of_lt (hc.trans_lt (by rw [hr]; simp)))
  exact ((indep_iff_eRk_eq_encard_of_finite hf).mpr
    ((M.eRk_le_encard _).antisymm (hc.trans ha))).isBase_of_eRk_ge hf ha

def mapRows (p : β → γ) (B : ι → Set β) (i : ι) := p '' B i

def mapLabel (p : β → γ) (B : ι → Set β) (x : Labels B) : Labels (mapRows p B) :=
  ⟨x.1,p (point x),⟨point x,x.2.2,rfl⟩⟩

lemma mapLabel_surj (p : β → γ) (B : ι → Set β) : Function.Surjective (mapLabel p B) := by
  rintro ⟨i,y,⟨x,hx,rfl⟩⟩
  exact ⟨⟨i,x,hx⟩,rfl⟩

lemma mapLabel_inj (hm : M.eRank = n) (hn : N.eRank = n)
    (hb : ∀ i, M.IsBase (B i)) (hc : ∀ i, N.IsBase (mapRows p B i)) :
    Function.Injective (mapLabel p B) := by
  intro x y he
  have hi : x.1 = y.1 := congrArg (Sigma.fst : Labels (mapRows p B) → ι) he
  have hp : p (point x) = p (point y) := congrArg point he
  have hu : InjOn p (B y.1) := by
    have hf := Set.finite_of_encard_eq_coe ((hb y.1).encard_eq_eRank.trans hm)
    refine injOn_of_ncard_image_eq ?_ hf
    change (mapRows p B y.1).ncard = _
    rw [ncard,ncard,(hc _).encard_eq_eRank,(hb _).encard_eq_eRank,hm,hn]
  exact point_inj_row B y.1 hi rfl (hu (show point x ∈ B y.1 from hi ▸ x.2.2) y.2.2 hp)

theorem pullback (hm : M.eRank = n) (hn : N.eRank = n)
    (hb : ∀ i, M.IsBase (B i)) (hc : ∀ i, N.IsBase (mapRows p B i))
    (h : DoesNotRaise M N p (⋃ i, B i))
    (hw : Rearrangement N (mapRows p B)) : Rearrangement M B := by
  obtain ⟨b,hr,hi,hb'⟩ := hw
  let g := mapLabel p B
  have hginj : Function.Injective g := mapLabel_inj hm hn hb hc
  have hp (j : ι) : InjOn point (fiber (b ∘ g) j) := by
    intro x hx y hy he
    exact hginj (hi j hx hy (congrArg p he))
  refine ⟨b ∘ g,fun j x hx y hy he => hginj (hr j hx hy he),hp,?_⟩
  intro j
  have he : g '' fiber (b ∘ g) j = fiber b j := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    intro hx
    obtain ⟨y,rfl⟩ := mapLabel_surj p B x
    exact ⟨y,hx,rfl⟩
  have ht : point '' fiber (b ∘ g) j ⊆ ⋃ i, B i := by
    rintro _ ⟨x,_,rfl⟩
    exact mem_iUnion.mpr ⟨x.1,x.2.2⟩
  have hi' : p '' (point '' fiber (b ∘ g) j) = point '' fiber b j := by
    rw [← he,image_image,image_image]
    rfl
  have hc' := (hb' j).indep.eRk_eq_encard.trans (hb' j).encard_eq_eRank
  refine base_of_full hm ?_ ?_
  · have hv := h _ ht
    rwa [hi',hc',hn,← hm] at hv
  rw [(hp j).encard_image,← hginj.injOn.encard_image,he,← (hi j).encard_image,
    (hb' j).encard_eq_eRank,hn,hm]

end Rota
