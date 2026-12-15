import Arithmetic.Bases.Triangles.RotaTriangleReference

/-!
# Disjoint local replacements in a group table

Each replacement may act on its own part of the reference square. Local
coverage of *old* projected pairs suffices, with no multiplicity hypotheses.
A surjection of the finite reference square onto itself is injective.
-/
noncomputable section
namespace Rota.Triangle.Trade
open Set
open scoped Classical
variable {G τ : Type*} [Group G]

structure Patch (T : τ → Tri G) (P₀ : Set (Tri G)) where
  support : τ → Set (Tri G)
  change : τ → Tri G → Tri G
  sub : ∀ t, support t ⊆ reference
  avoid : ∀ t, Disjoint (support t) P₀
  separate : Pairwise fun t u => Disjoint (support t) (support u)
  target : ∀ t, T t ∈ change t '' support t
  cover : ∀ t i p, p ∈ support t → ∃ z ∈ support t,
    change t z i = p i ∧ change t z (i+1) = p (i+1)

namespace Patch
variable {T : τ → Tri G} {P₀ : Set (Tri G)} (A : Patch T P₀)

/-- Simultaneously make all the replacements. -/
def apply (p : Tri G) : Tri G :=
  if h : ∃ t, p ∈ A.support t then A.change h.choose p else p

lemma on_support (t : τ) {p : Tri G} (hp : p ∈ A.support t) :
    A.apply p = A.change t p := by
  have h : ∃ u, p ∈ A.support u := ⟨t,hp⟩
  have he : h.choose = t := by
    by_contra hn
    exact Set.disjoint_left.1 (A.separate hn) h.choose_spec hp
  rw [apply,dif_pos h,he]

lemma off_support {p : Tri G} (hp : ¬∃ t, p ∈ A.support t) :
    A.apply p = p := dif_neg hp

lemma keep {p : Tri G} (hp : p ∈ P₀) : A.apply p = p := by
  apply A.off_support
  rintro ⟨t,ht⟩
  exact Set.disjoint_left.1 (A.avoid t) ht hp

lemma applied_target (t : τ) : T t ∈ A.apply '' A.support t := by
  rcases A.target t with ⟨p,hp,e⟩
  exact ⟨p,hp,(A.on_support t hp).trans e⟩

lemma global_cover (i : Fin 3) (p : Tri G) (hp : p ∈ reference) :
    ∃ z ∈ reference, A.apply z i = p i ∧ A.apply z (i+1) = p (i+1) := by
  by_cases h : ∃ t, p ∈ A.support t
  · obtain ⟨t,ht⟩ := h
    obtain ⟨z,hz,hs⟩ := A.cover t i p ht
    exact ⟨z,A.sub t hz,by rw [A.on_support t hz]; exact hs⟩
  exact ⟨p,hp,by rw [A.off_support h]; exact ⟨rfl,rfl⟩⟩

/-- Complete each new projected pair to the unique old reference triple. -/
def project (i : Fin 3) (p : ↥(reference (G:=G))) : ↥(reference (G:=G)) :=
  ⟨ref i (A.apply p i) (A.apply p (i+1)),ref_mem ..⟩

lemma project_surjective (i : Fin 3) : Function.Surjective (A.project i) := by
  intro p
  obtain ⟨z,hz,h₁,h₂⟩ := A.global_cover i p p.property
  refine ⟨⟨z,hz⟩, Subtype.ext ?_⟩
  change ref i (A.apply z i) (A.apply z (i+1)) = p.val
  rw [h₁,h₂,ref_eq _ p.property]

variable [Fintype G]

lemma separate_pair (i : Fin 3) {p z : Tri G} (hp : p ∈ reference)
    (hz : z ∈ reference) (h₁ : A.apply p i = A.apply z i)
    (h₂ : A.apply p (i+1) = A.apply z (i+1)) : p = z := by
  have hi : Function.Injective (A.project i) :=
    Finite.injective_iff_surjective.mpr (A.project_surjective i)
  have he : A.project i ⟨p,hp⟩ = A.project i ⟨z,hz⟩ := by
    apply Subtype.ext
    change ref i (A.apply p i) (A.apply p (i+1)) = ref i (A.apply z i) (A.apply z (i+1))
    rw [h₁,h₂]
  exact congrArg Subtype.val (hi he)

lemma injective : Set.InjOn A.apply reference := by
  intro p hp z hz e
  exact A.separate_pair 0 hp hz (by rw [e]) (by rw [e])

lemma square : Square (A.apply '' reference) := by
  intro i x y
  obtain ⟨p,hp,h₁,h₂⟩ := A.global_cover i _ (ref_mem i x y)
  rw [ref_fst] at h₁
  rw [ref_snd] at h₂
  refine ⟨A.apply p,⟨Set.mem_image_of_mem A.apply hp,h₁,h₂⟩,?_⟩
  rintro _ ⟨⟨z,hz,rfl⟩,k₁,k₂⟩
  exact congrArg A.apply (A.separate_pair i hz hp (k₁.trans h₁.symm) (k₂.trans h₂.symm))

include A in
theorem install (old : P₀ ⊆ reference) :
    ∃ L : Set (Tri G), Square L ∧ P₀ ⊆ L ∧ Set.range T ⊆ L ∧
      Disjoint P₀ (Set.range T) ∧ Function.Injective T := by
  refine ⟨_,A.square,?_,?_,?_,?_⟩
  · intro p hp
    exact ⟨p,old hp,A.keep hp⟩
  · rintro _ ⟨t,rfl⟩
    exact Set.image_mono (A.sub t) (A.applied_target t)
  · rw [Set.disjoint_left]
    rintro _ h₀ ⟨t,rfl⟩
    obtain ⟨p,hp,e⟩ := A.applied_target t
    have eq : p = T t := A.injective (A.sub t hp) (old h₀) (e.trans (A.keep h₀).symm)
    exact Set.disjoint_left.1 (A.avoid t) hp (eq.symm ▸ h₀)
  · intro t u htu
    obtain ⟨p,hp,e⟩ := A.applied_target t
    obtain ⟨z,hz,f⟩ := A.applied_target u
    have eq : p = z := A.injective (A.sub t hp) (A.sub u hz) (e.trans (htu.trans f.symm))
    by_contra h
    exact Set.disjoint_left.1 (A.separate h) hp (eq.symm ▸ hz)

end Patch
end Rota.Triangle.Trade
