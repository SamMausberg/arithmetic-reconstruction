import Arithmetic.Bases.Types.RotaDenseDef
import Arithmetic.Bases.Types.RotaSageComplete

/-!
# Distinguishing repeated-row labels

The label of a point includes its basis type. The rank of a set of
labels is the rank of its image in the original ground set. Thus the
label sets are finite and disjoint even if the original bases overlap.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

variable {α β ι κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq κ]
    [Fintype κ] [Fintype ι] {R : Rank α} {n : ℕ}

def induced (R : Rank α) (f : β → α) : Rank β := R.expand (fun y ↦ {f y})

lemma induced_apply (R : Rank α) (f : β → α) (X : Finset β) :
    induced R f X = R (X.image f) := by
  simp only [induced,Rank.expand_apply,biUnion_singleton]

lemma induced_bound (f : β → α) (hr : Bound R n) : Bound (induced R f) n := by
  constructor
  · intro X
    rw [induced_apply]
    exact (hr.cap _).trans card_image_le
  · intro X
    rw [induced_apply]
    exact hr.top _

def induced_projection (f : β → α) (hr : Bound R n) (F : Finset α) :
    Projection (induced R f) n where
  r := induced (R.contract F) f
  q := n - R F
  bound := induced_bound f (by
    constructor
    · intro X
      rw [Rank.contract_apply]
      have := hr.union F X
      omega
    · intro X
      rw [Rank.contract_apply]
      exact Nat.sub_le_sub_right (hr.top _) _)
  full := by
    intro X hX
    have he := hX.rank
    rw [induced_apply] at he ⊢
    exact rank_project he hr F

abbrev Bundle (A : κ → Finset α) := Σ u, ↥(A u)

def unlabel {A : κ → Finset α} (x : Bundle A) := x.2.val

variable {A : κ → Finset α}

omit [DecidableEq α] [Fintype κ] in
lemma fibre_inj (X : Finset (Bundle A)) (u : κ) :
    Set.InjOn (@unlabel α κ A) ↑(X.filter (fun x ↦ x.1 = u)) := by
  rintro ⟨i,x⟩ hi ⟨j,y⟩ hj he
  have hi' : i = u := (mem_filter.mp hi).2
  have hj' : j = u := (mem_filter.mp hj).2
  subst i j
  have hxy : x = y := Subtype.ext he
  rw [hxy]

lemma fibre_basis (hA : ∀ u, Basis R n (A u)) (u : κ) :
    Basis (induced R (@unlabel α κ A)) n (univ.filter (fun x ↦ x.1 = u)) := by
  have he : (univ.filter (fun x : Bundle A ↦ x.1 = u)).image unlabel = A u := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨v,y⟩,hy,rfl⟩ := mem_image.mp hx
      have hv : v = u := (mem_filter.mp hy).2
      subst v
      exact y.property
    · intro hx
      exact mem_image.mpr ⟨⟨u,⟨x,hx⟩⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  constructor
  · rw [←card_image_of_injOn (fibre_inj _ _),he]
    exact (hA u).size
  · rw [induced_apply,he]
    exact (hA u).rank

def sectionAt (V : ι → Finset (Bundle A)) (u : κ) (j : ι) : Finset α :=
  ((V j).filter fun x ↦ x.1 = u).image unlabel

omit [Fintype κ] in
lemma section_profile (V : ι → Finset (Bundle A)) (a : κ → ℕ)
    (hq : ∀ j u, ((V j).filter (fun x ↦ x.1 = u)).card = a u)
    (hf : ∀ x, freq V x = a x.1) (u : κ) :
    Profile (A u) (sectionAt V u) (a u) (a u) := by
  constructor
  · intro j x hx
    obtain ⟨⟨v,y⟩,hy,rfl⟩ := mem_image.mp hx
    have hv : v = u := (mem_filter.mp hy).2
    subst v
    exact y.property
  · intro j
    rw [sectionAt,card_image_of_injOn (fibre_inj _ _),hq]
  · intro x hx
    let z : Bundle A := ⟨u,⟨x,hx⟩⟩
    have he (j) : x ∈ sectionAt V u j ↔ z ∈ V j := by
      constructor
      · intro h
        obtain ⟨⟨v,y⟩,hy,hy'⟩ := mem_image.mp h
        have hv : v = u := (mem_filter.mp hy).2
        subst v
        have he : y = (⟨x,hx⟩ : ↥(A u)) := Subtype.ext hy'
        rw [he] at hy
        exact (mem_filter.mp hy).1
      · intro h
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨h,rfl⟩,rfl⟩
    unfold freq
    simp_rw [he]
    exact hf z

omit [Fintype ι] in
lemma section_union (V : ι → Finset (Bundle A)) (j : ι) :
    univ.biUnion (fun u ↦ sectionAt V u j) = (V j).image unlabel := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact mem_image_of_mem _ (mem_filter.mp hy).1
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨y.1,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨hy,rfl⟩)⟩

end Rota.Dense
