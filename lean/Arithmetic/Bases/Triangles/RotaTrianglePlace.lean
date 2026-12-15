import Arithmetic.Bases.Triangles.RotaTrianglePlaceExtend

/-!
# Embedding sparse lists with disjoint reservations

The map agrees with the anchors but is only required to be injective on
same-part neighbours of any formal vertex. Each triple touches at most
five values per part, even in the intermediate stages of the algorithm.
-/
noncomputable section
namespace Rota.Triangle
open Set
open scoped Classical
variable {G α τ : Type*}
namespace Positive.Place
variable [Group G]
variable {H : Positive α τ} {a : α} {S : Set α} {f : α → G}
    {R : τ → Set (Tri G)} {κ : τ → Fin 3} {P₀ : Set (Tri G)} {K : ℕ} {z : G}

local notation "ι₀" => H.color a
local notation "r₀" => (fun (t : τ) => f (H.edge t (H.color a+1)))
local notation "c₀" => (fun (t : τ) => f (H.edge t (H.color a+2)))

variable [Fintype G] [Fintype τ]

omit [Fintype G] in
lemma start (P₀ : Set (Tri G)) (hf : H.Fixed f) (hs : H.Small K) :
    Good H H.anchor f (fun _ => ∅) (fun _ => 0) P₀ K := by
  have eq {t u : τ} {i : Fin 3} (ht : H.edge t i ∈ H.anchor)
      (hu : H.edge u i ∈ H.anchor) (e : f (H.edge t i) = f (H.edge u i)) :
      H.edge t i = H.edge u i :=
    hf ht hu (Prod.ext ((H.proper t _).trans (H.proper u _).symm) e)
  refine ⟨?_,by simp,?_,by simp,fun _ _ _ => by simp,?_,?_⟩
  · exact fun t u i j hij hi ht hu e => H.linear t u i j hij hi (eq ht hu e)
  · intro i x
    let A := {t | touch H H.anchor f (fun _ => ∅) t i x}
    have he (t : τ) (ht : t ∈ A) : H.edge t i ∈ H.anchor ∧ f (H.edge t i) = x :=
      ht.resolve_right (by simp)
    change A.ncard ≤ _
    rcases A.eq_empty_or_nonempty with hz|⟨u,hu⟩
    · simp [hz]
    have su := he _ hu
    have sub : A ⊆ H.incident (H.edge u i) := by
      intro t ht
      show H.edge t (H.color (H.edge u i)) = H.edge u i
      rw [H.proper]
      exact eq (he _ ht).1 su.1 ((he _ ht).2.trans su.2.symm)
    exact (ncard_le_ncard sub).trans ((hs.high _ su.1).trans (by omega))
  · intro t i h₁ h₂
    exact ((show ∀ j : Fin 3, j ≠ j+1 by decide) i (H.single t _ _ h₁ h₂)).elim
  intro t ht
  exact ((show (0 : Fin 3) ≠ 1 by decide) (H.single t 0 1 (ht 0) (ht 1))).elim

lemma Good.finish (h : Good H univ f R κ P₀ K) (lo : 100 ≤ K)
    (old : ∀ i x, {p ∈ P₀ | p i = x}.ncard ≤ K) :
    Ready K P₀ (H.targets f) κ := by
  have hf t := h.full t (fun _ => mem_univ _)
  refine ⟨fun t => (hf t).1,fun t => (h.safe t).mono_left (hf t).2,
    fun t u hne => (h.apart hne).mono (hf t).2 (hf u).2,?_⟩
  intro i x
  refine le_trans ?_ (h.line_bound lo old i x)
  refine ncard_le_ncard ?_
  rintro p ⟨(hp|hp),he⟩
  · exact ⟨Or.inl hp,he⟩
  obtain ⟨t,ht⟩ := mem_iUnion.mp hp
  exact ⟨Or.inr (mem_iUnion.mpr ⟨t,(hf t).2 ht⟩),he⟩

end Positive.Place

open Positive.Place

variable [Group G] [Fintype G]

theorem Positive.place [Fintype α] [Fintype τ] (H : Positive α τ) (f₀ : α → G)
    (P₀ : Set (Tri G)) (K : ℕ) (hf : H.Fixed f₀) (hs : H.Small K) (lo : 100 ≤ K)
    (hi : 1200*K ≤ Fintype.card G) (old : ∀ i x, {p ∈ P₀ | p i = x}.ncard ≤ K) :
    ∃ f : α → G, Set.EqOn f f₀ H.anchor ∧ ∃ κ : τ → Fin 3, Ready K P₀ (H.targets f) κ := by
  have go : ∃ f : α → G, Set.EqOn f f₀ H.anchor ∧ ∃ R κ,
      Good H (H.anchorᶜ ∪ H.anchor) f R κ P₀ K := by
    refine Set.Finite.induction_on_subset (motive := fun S _ => ∃ f : α → G,
      Set.EqOn f f₀ H.anchor ∧ ∃ R κ, Good H (S ∪ H.anchor) f R κ P₀ K)
      _ (Set.toFinite _) ?_ ?_
    · simp only [empty_union]
      exact ⟨f₀,fun _ _ => rfl,_,_,start P₀ hf hs⟩
    intro a S ha _ _ ih
    obtain ⟨f,hf',R,κ,hg⟩ := ih
    obtain ⟨z,hz⟩ := hg.choose hs lo hi old ha
    rw [insert_union]
    refine ⟨put f a z,?_,_,_,hg.extend hz (hs.low a ha)⟩
    intro v hv
    have e : v ≠ a := fun he => ha (he ▸ hv)
    exact (if_neg e).trans (hf' hv)
  rw [compl_union_self] at go
  obtain ⟨f,hf',R,κ,hg⟩ := go
  exact ⟨f,hf',κ,hg.finish lo old⟩

theorem installation (G : Type*) [Group G] [Fintype G] : Installation G := by
  intro α τ _ _ H f₀ P₀ K
  exact Positive.place H f₀ P₀ K

end Rota.Triangle
