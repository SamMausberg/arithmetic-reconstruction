import Arithmetic.Bases.Types.RotaDenseMask

/-! # Implementing a separating family by quota-sized columns -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

variable {α κ ι : Type*} [DecidableEq α] [DecidableEq κ] [Fintype κ]
    {R : Rank α} {n m k z h : ℕ} {M S : Finset α} {c : α → κ} {a : κ → ℕ}

/-- Split a set into a fixed number of small pieces, allowing empty pieces. -/
lemma pieces (hs : S.card ≤ m*z) :
    ∃ X : Fin m → Finset α, univ.biUnion X = S ∧ ∀ j, (X j).card ≤ z := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin m × Fin z) by simpa using hs)
  let A (j : Fin m) := univ.filter fun x : ↥S ↦ (e x).1 = j
  let X (j) := (A j).image Subtype.val
  refine ⟨X,?_,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hj
      exact y.property
    · intro hx
      let y : ↥S := ⟨x,hx⟩
      exact mem_biUnion.mpr ⟨(e y).1,mem_univ _,mem_image.mpr ⟨y,
        mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩
  · intro j
    refine card_image_le.trans ?_
    have hi : Set.InjOn (fun x : ↥S ↦ (e x).2) ↑(A j) := by
      intro x hx y hy he
      exact e.injective (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he)
    simpa using card_le_card_of_injOn (t := (univ : Finset (Fin z))) _
      (fun _ _ ↦ mem_univ _) hi

abbrev Packet (k : ℕ) := Fin (8*k^2)
abbrev Pair (k : ℕ) := Packet k × Packet k

lemma directed (p : Size n k h) (hm : M.card = n) (hs : S ⊆ M)
    (ha : ∀ u, n ≤ k*a u)
    (hw : ∀ u, 2*k^2*a u+n ≤ 2*k^2*(M.filter (fun x ↦ c x = u)).card) :
    ∃ V : Pair k → Finset α, Balanced c a M V ∧
      ∀ (P : Projection R n) (D : Pick P M), D.bonus S (M \ S) ≤ ∑ j, D.slack (V j) := by
  have hM := hm.le.trans p.chunk_le
  obtain ⟨X,hX,hx⟩ := pieces ((card_le_card hs).trans hM)
  obtain ⟨Y,hY,hy⟩ := pieces ((card_le_card (show M \ S ⊆ M from sdiff_subset)).trans hM)
  have h1 (i : Packet k) : X i ⊆ S :=
    fun _ h ↦ hX.le (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  have h2 (j : Packet k) : Y j ⊆ M \ S :=
    fun _ h ↦ hY.le (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
  choose V hv hd ht hq using fun e : Pair k ↦ fill_marked p ha ((h1 e.1).trans hs)
    (disjoint_sdiff.mono (h1 e.1) (h2 e.2)) (hx e.1) (hy e.2) hw
  refine ⟨V,⟨ht,hq⟩,?_⟩
  intro P D
  have hh := D.by_pieces X Y V (fun i j ↦ hv (i,j)) (fun i j ↦ hd (i,j))
  rwa [hX,hY] at hh

lemma sides (p : Size n k h) (hm : M.card = n) (hs : S ⊆ M)
    (ha : ∀ u, n ≤ k*a u)
    (hw : ∀ u, 2*k^2*a u+n ≤ 2*k^2*(M.filter (fun x ↦ c x = u)).card) :
    ∃ V : Bool × Pair k → Finset α, Balanced c a M V ∧
      ∀ (P : Projection R n) (D : Pick P M),
        P.r S + P.r (M \ S) - P.q ≤ ∑ j, D.slack (V j) := by
  obtain ⟨X,hx,ht⟩ := directed (R := R) p hm hs ha hw
  obtain ⟨Y,hy,hu⟩ := directed (R := R) p hm (show M \ S ⊆ M from sdiff_subset) ha hw
  let V (e : Bool × Pair k) := if e.1 then X e.2 else Y e.2
  refine ⟨V,⟨?_,?_⟩,?_⟩
  · rintro ⟨b,i⟩
    cases b
    · exact hy.1 i
    · exact hx.1 i
  · rintro ⟨b,i⟩
    cases b
    · exact hy.2 i
    · exact hx.2 i
  · intro P D
    rw [D.cut_eq hs,Fintype.sum_prod_type,Fintype.sum_bool]
    have h := hu P D
    rw [sdiff_sdiff_eq_self hs] at h
    exact Nat.add_le_add (ht P D) h

omit [DecidableEq α] [Fintype κ] in
lemma pad [Fintype ι] (V : ι → Finset α) (hv : Balanced c a M V)
    (hx : ∃ X, X ⊆ M ∧ Quota c a X) (hm : Fintype.card ι ≤ m) :
    ∃ W : Fin m → Finset α, Balanced c a M W ∧
      ∀ f : Finset α → ℕ, ∑ j, f (V j) ≤ ∑ j, f (W j) := by
  obtain ⟨X,hx,hq⟩ := hx
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin m) by simpa using hm)
  let W := Function.extend e V (fun _ ↦ X)
  have he (j : ι) : W (e j) = V j := e.injective.extend_apply _ _ _
  have hh (i : Fin m) : W i ⊆ M ∧ Quota c a (W i) := by
    by_cases hu : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := hu
      rw [he]
      exact ⟨hv.1 j,hv.2 j⟩
    · unfold W
      rw [Function.extend_apply' _ _ _ hu]
      exact ⟨hx,hq⟩
  refine ⟨W,⟨fun i ↦ (hh i).1,fun i ↦ (hh i).2⟩,?_⟩
  intro f
  have hi := sum_le_sum_of_subset (f := fun i ↦ f (W i)) (subset_univ (univ.image e))
  rw [sum_image e.injective.injOn] at hi
  simpa only [he] using hi

end Rota.Dense
