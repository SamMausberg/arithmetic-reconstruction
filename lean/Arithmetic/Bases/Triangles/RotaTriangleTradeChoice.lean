import Arithmetic.Bases.Triangles.RotaTriangleTradeCount

/-! # Choosing a helper row of opposite sign -/
noncomputable section
namespace Rota.Triangle.Trade.Site
open Set
open scoped Classical

variable {G : Type*} [Group G] (w : Site G) (B : Set (Tri G)) (H : Fin 3 → Set G)

def hits (l : Fin 6) : Set G := {q | w.helper q l ∈ B}

def loads (l : Fin 6) (i : Fin 3) : Set G := {q | i ≠ w.fixed l ∧ w.helper q l i ∈ H i}

def bad : Set G := insert w.r (⋃ l, w.hits B l ∪ ⋃ i, w.loads H l i)

variable [Fintype G] {K : ℕ}

lemma hits_card (hB : ∀ i x, {p ∈ B | p i = x}.ncard ≤ 90*K) (l : Fin 6) :
    (w.hits B l).ncard ≤ 90*K := by
  obtain ⟨p,_,hp⟩ := w.fixed_root l
  refine le_trans (Set.ncard_le_ncard_of_injOn (fun q => w.helper q l) ?_
    (w.helper_inj l).injOn) (hB (w.fixed l) (p (w.fixed l)))
  intro q hq
  exact ⟨hq,hp q⟩

lemma loads_card (hH : ∀ i, (H i).ncard ≤ K) (l : Fin 6) (i : Fin 3) :
    (w.loads H l i).ncard ≤ K := by
  refine le_trans (Set.ncard_le_ncard_of_injOn (fun q => w.helper q l i) ?_ ?_) (hH i)
  · intro q hq
    exact hq.2
  · intro q hq z _ e
    exact w.moving_inj l i hq.1 e

lemma bad_card (hB : ∀ i x, {p ∈ B | p i = x}.ncard ≤ 90*K) (hH : ∀ i, (H i).ncard ≤ K) :
    (w.bad B H).ncard ≤ 558*K + 1 := by
  refine (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine le_trans (union_card (n:=90*K + 3*K) _ ?_) (by omega)
  intro l
  exact (Set.ncard_union_le _ _).trans
    (Nat.add_le_add (w.hits_card B hB l) (union_card _ (w.loads_card H hH l)))

/-- At most 558K+1 rows are forbidden, fewer than the opposite-sign class.
Opposite signs exclude U and V. Excluding R separately suffices for all
the additional row and column inequalities. -/
theorem choose {χ : G → Bool} (sign : Signed χ) (hoff : w.s ≠ w.a)
    (lo : 100 ≤ K) (hi : 1200*K ≤ Fintype.card G)
    (hB : ∀ i x, {p ∈ B | p i = x}.ncard ≤ 90*K) (hH : ∀ i, (H i).ncard ≤ K) :
    ∃ q, w.Good q ∧ Disjoint (Set.range (w.helper q)) B ∧
      ∀ l i, i ≠ w.fixed l → w.helper q l i ∉ H i := by
  have he : ∃ q, χ q ≠ χ w.u ∧ q ∉ w.bad B H := by
    by_contra hn
    have hs : {q | χ q ≠ χ w.u} ⊆ w.bad B H := by
      intro q hq
      by_contra h
      exact hn ⟨q,hq,h⟩
    have ht := (Set.ncard_le_ncard hs).trans (w.bad_card B H hB hH)
    have hm := sign.many (χ w.u)
    rw [Set.ncard_univ,Nat.card_eq_fintype_card] at hm
    omega
  obtain ⟨q,hq,ok⟩ := he
  have hr : q ≠ w.r := fun e => ok (.inl e)
  refine ⟨q,w.good sign hoff hr hq,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨l,rfl⟩ hl
    exact ok (.inr (Set.mem_iUnion.2 ⟨l,.inl hl⟩))
  · intro l i hi hm
    exact ok (.inr (Set.mem_iUnion.2 ⟨l,.inr (Set.mem_iUnion.2 ⟨i,hi,hm⟩)⟩))

end Rota.Triangle.Trade.Site
