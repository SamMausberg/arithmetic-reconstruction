import Arithmetic.Bases.Triangles.RotaTrianglePlaceCount

/-! The partial embedding and upper bounds on point incidence. -/
noncomputable section
namespace Rota.Triangle
open Set
open scoped Classical
variable {G α τ : Type*}
namespace Positive.Place

variable (H : Positive α τ) (S : Set α) (f : α → G) (R : τ → Set (Tri G))

def touch (t : τ) (i : Fin 3) (x : G) : Prop :=
  (H.edge t i ∈ S ∧ f (H.edge t i) = x) ∨ ∃ p ∈ R t, p i = x

def load (i : Fin 3) (x : G) := {t | touch H S f R t i x}.ncard
def heavy (K : ℕ) (i : Fin 3) := {x | 2*K ≤ load H S f R i x}
def covered (P₀ : Set (Tri G)) : Set (Tri G) := P₀ ∪ ⋃ t, R t

def Separated : Prop :=
  ∀ t u i j, i ≠ j → H.edge t i = H.edge u i →
    H.edge t j ∈ S → H.edge u j ∈ S → f (H.edge t j) = f (H.edge u j) → t = u

variable [Group G]

structure Good (κ : τ → Fin 3) (P₀ : Set (Tri G)) (K : ℕ) : Prop where
  sep : Separated H S f
  small : ∀ t, (R t).ncard ≤ 4
  cap : ∀ i x, load H S f R i x ≤ 2*K+4
  safe : ∀ t, Disjoint (R t) P₀
  apart : Pairwise fun t u => Disjoint (R t) (R u)
  pair : ∀ t i, H.edge t i ∈ S → H.edge t (i+1) ∈ S →
    ref i (f (H.edge t i)) (f (H.edge t (i+1))) ∈ R t
  full : ∀ t, (∀ i, H.edge t i ∈ S) →
    H.targets f t (κ t+2) ≠ third (H.targets f t (κ t)) (H.targets f t (κ t+1)) ∧
    rootSet (H.targets f) κ t ⊆ R t

variable {H S f R} {κ : τ → Fin 3} {P₀ : Set (Tri G)} {K : ℕ}
variable [Fintype G] [Fintype τ]

lemma Good.heavy_bound (h : Good H S f R κ P₀ K) (hs : H.Small K)
    (lo : 100 ≤ K) (i : Fin 3) : (heavy H S f R K i).ncard ≤ K := by
  let E : Set (τ × G) := {p | touch H S f R p.1 i p.2}
  have hub (t : τ) : (Regular.part E Prod.fst t).ncard ≤ 5 := by
    let V := insert (f (H.edge t i)) ((fun p => p i) '' R t)
    have hV : V.ncard ≤ 5 :=
      (ncard_insert_le _ _).trans (Nat.add_le_add_right
        ((ncard_image_le (s := R t) (f := fun p => p i)).trans (h.small t)) 1)
    refine (ncard_le_ncard_of_injOn Prod.snd ?_ ?_).trans hV
    · rintro ⟨u,x⟩ ⟨hu,(e : u = t)⟩
      subst u
      rcases (show touch H S f R t i x from hu) with ⟨_,rfl⟩|⟨p,hp,rfl⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨p,hp,rfl⟩
    rintro ⟨u,x⟩ ⟨_,rfl⟩ ⟨v,y⟩ ⟨_,e⟩ (e' : x=y)
    exact Prod.ext e.symm e'
  have he : E.ncard ≤ Nat.card τ * 5 := by
    rw [Regular.count_all E Prod.fst,Nat.card_eq_fintype_card]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun t _ => hub t)).trans (by simp)
  let W := heavy H S f R K i
  have hl (x : G) (hx : x ∈ W.toFinset) : 2*K ≤ (Regular.part E Prod.snd x).ncard := by
    have hh : x ∈ W := mem_toFinset.mp hx
    refine le_trans (show 2*K ≤ load H S f R i x from hh) ?_
    unfold load
    exact ncard_le_ncard_of_injOn (t := Regular.part E Prod.snd x) (fun t => (t,x)) (fun t ht => ⟨ht,rfl⟩)
      (fun _ _ _ _ h' => congrArg Prod.fst h')
  have hw : W.ncard * (2*K) ≤ E.ncard := by
    have ha := Finset.sum_le_sum hl
    rw [Finset.sum_const,Nat.nsmul_eq_mul,← Regular.count_on] at ha
    rw [ncard_eq_toFinset_card']
    exact ha.trans (ncard_le_ncard (fun _ hp => hp.1))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*K from by omega)
  have hz := hs.total
  change W.ncard * (2*K) ≤ _
  exact hw.trans (he.trans (by nlinarith))

lemma Good.line_bound (h : Good H S f R κ P₀ K) (lo : 100 ≤ K)
    (old : ∀ i x, {p ∈ P₀ | p i = x}.ncard ≤ K) (i : Fin 3) (x : G) :
    {p ∈ covered R P₀ | p i = x}.ncard ≤ 12*K := by
  let W := {t | touch H S f R t i x}
  have hw := union_bound W R 4 (fun t _ => h.small t)
  have hl : W.ncard ≤ 2*K+4 := h.cap _ _
  refine le_trans ?_ ((ncard_union_le {p ∈ P₀ | p i = x} (⋃ t ∈ W, R t)).trans
    ((Nat.add_le_add (old i x) hw).trans (by omega)))
  refine ncard_le_ncard ?_
  rintro p ⟨(hp|hp),he⟩
  · exact Or.inl ⟨hp,he⟩
  obtain ⟨t,ht⟩ := mem_iUnion.mp hp
  exact Or.inr (mem_iUnion₂.mpr ⟨t,Or.inr ⟨p,ht,he⟩,ht⟩)

end Positive.Place
end Rota.Triangle
