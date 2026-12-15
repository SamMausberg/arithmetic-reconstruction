import Arithmetic.Bases.Packing.RotaCoreBudget

/-! Labelled occurrences of a high-girth family.
The projection to physical points is injective on independent sets.
A short wall spans a point only if it already contains a copy. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    {M : Matroid α} {c : α → ι} {p : α → β} {n d : ℕ}
    {F T X Y : Set α} {U : Set β} {E : Set ι}

structure Geometry (M : Matroid α) (p : α → β) (n d : ℕ) : Prop where
  ground : M.E = Set.univ
  bound : ∀ X, rk M X ≤ (p '' X).ncard
  short : ∀ X, (p '' X).ncard ≤ n-d → rk M X = (p '' X).ncard
  narrow : ∀ X, rk M X < n-d → rk M X = (p '' X).ncard
  parallel : ∀ x X, p x ∈ p '' X → x ∈ M.closure X

def outer (p : α → β) (U : Set β) (F : Set α) := {x | x ∉ F ∧ p x ∉ U}

omit [Fintype ι] in
lemma geometry (Q : Matroid β) (p : α → β) (hg : Q.E = Set.univ) (hh : HighGirth Q n d) :
    Geometry (Q.comap p) p n d := by
  have he : (Q.comap p).E = Set.univ := by simp [hg]
  have hr (X : Set α) : rk (Q.comap p) X = rk Q (p '' X) := by
    simp only [rk,Q.eRk_comap]
  refine ⟨he,fun X ↦ (hr X).trans_le (rk_cap _ _),?_,?_,?_⟩
  · exact fun X hx ↦ (hr X).trans (rk_of_indep (hh _ hx))
  · intro X hx
    rw [hr] at hx ⊢
    apply rk_of_indep
    apply hh
    by_contra! hu
    obtain ⟨Y,hy,he⟩ := Set.exists_subset_card_eq hu.le
    have hm := rk_mono Q hy
    rw [rk_of_indep (hh _ he.le),he] at hm
    exact hx.not_ge hm
  · intro x X hx
    by_contra hn
    have hu := rk_insert_of_notMem
      (show x ∈ (Q.comap p).E \ (Q.comap p).closure X from ⟨by simp [hg],hn⟩)
    rw [hr,hr,Set.image_insert_eq,Set.insert_eq_of_mem hx] at hu
    exact Nat.succ_ne_self _ hu.symm

omit [Fintype β] [Fintype ι] in
lemma Geometry.inj (g : Geometry M p n d) (hx : M.Indep X) : Set.InjOn p X := by
  have hh := g.bound X
  rw [rk_of_indep hx] at hh
  exact Set.injOn_of_ncard_image_eq (le_antisymm ncard_image_le hh)

omit [Fintype β] [Fintype ι] in
lemma Geometry.free (g : Geometry M p n d) (h : Set.InjOn p X) (hs : X.ncard ≤ n-d) :
    M.Indep X := by
  apply indep_rk
  rw [g.short X (le_trans ncard_image_le hs),Set.ncard_image_of_injOn h]

omit [Fintype β] [Fintype ι] in
lemma Geometry.copies (g : Geometry M p n d) (U : Set β) (F : Set α) :
    Copies M F (outer p U F) n d := by
  intro x hx X Y hi hno hyes hsize
  have hp : p x ∈ p '' Y := by
    by_contra hn
    have hk : (p '' (insert x Y)).ncard = Y.ncard + 1 := by
      rw [image_insert_eq,ncard_insert_of_notMem hn,ncard_image_of_injOn (g.inj hi)]
    have hv := g.short (insert x Y) (hk.trans_le hsize)
    have hw := rk_mono M (insert_subset hyes (M.subset_closure Y (by simp [g.ground])))
    rw [rk_closure,rk_of_indep hi,hv,hk] at hw
    omega
  obtain ⟨y,hy,hp⟩ := hp
  refine ⟨y,⟨hy,fun h ↦ hno (g.parallel _ _ ⟨y,h,hp⟩)⟩,?_⟩
  by_cases hf : y ∈ F
  · exact .inr hf
  exact .inl ⟨hf,fun he ↦ hx.2 (hp ▸ he)⟩

omit [Fintype β] [Fintype ι] in
lemma Geometry.add_free (g : Geometry M p n d) (hi : Set.InjOn p Y)
    (hs : rk M X < n-d) (h : rk M X + Y.ncard ≤ n-d) :
    rk M (Y ∪ X) - rk M X = (Y \ (p ⁻¹' (p '' X))).ncard := by
  have he := g.narrow X hs
  have hu : (p '' (Y ∪ X)).ncard ≤ n-d := by
    rw [Set.image_union]
    have hv := Set.ncard_union_le (p '' Y) (p '' X)
    rw [Set.ncard_image_of_injOn hi,← he] at hv
    omega
  rw [g.short _ hu,he,Set.image_union]
  have hv := Set.ncard_diff_add_ncard_of_subset (show p '' X ⊆ p '' Y ∪ p '' X from
    Set.subset_union_right)
  rw [Set.union_diff_right] at hv
  rw [← Set.ncard_image_of_injOn (hi.mono (show Y \ (p ⁻¹' (p '' X)) ⊆ Y from diff_subset)),
    Set.image_diff_preimage]
  omega

omit [Fintype β] [Fintype ι] in
lemma Geometry.flatten (g : Geometry M p n d) (X : Set α) :
    rk M (p ⁻¹' (p '' X)) = rk M X := by
  refine le_antisymm ?_ (rk_mono M (subset_preimage_image _ _))
  rw [← rk_closure M X]
  exact rk_mono M (fun _ hx ↦ g.parallel _ _ hx)

end Rota.Concentrated
