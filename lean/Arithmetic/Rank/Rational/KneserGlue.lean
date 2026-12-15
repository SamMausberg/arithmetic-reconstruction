import Arithmetic.Rank.Rational.KneserModel

/-!
# Agreement on overlaps

Two Boolean layers share a coordinate once their intersection has
at least 2m−1 elements. This remains true in positive characteristic.
-/
namespace RankGap.Kneser
open Finset Module Transfer Graph922
noncomputable section

variable {α K W : Type*} [DecidableEq α] [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {m N f r : ℕ}

theorem Tight.overlap {E E' D : Finset α} {P : Finset α → End K W}
    (T : Tight E m N P) (T' : Tight E' m N P)
    (h : D ⊆ E) (h' : D ⊆ E') (hs : 2*m ≤ D.card+1) {x : α} (hx : x ∈ D) :
    atom E m P x = atom E' m P x := by
  have hm := T.pos
  have h₀ := singleton_subset_iff.mpr hx
  have h₁ : ({x} : Finset α).card ≤ m := by rwa [card_singleton]
  obtain ⟨A,ha,hxA⟩ := superset h₀ h₁ (by omega)
  have hxA' := singleton_subset_iff.mp hxA
  have h₂ : m + (A.erase x).card ≤ D.card := by rw [card_erase_of_mem hxA',ha.2]; omega
  obtain ⟨B,hb,hxB,hd⟩ := avoid h₀ h₁
    (disjoint_singleton_left.mpr (notMem_erase x A)) h₂
  have he : A ∩ B = {x} := by
    refine Subset.antisymm (fun y hy => ?_) (subset_inter hxA hxB)
    obtain ⟨hya,hyb⟩ := mem_inter.mp hy
    by_contra hn
    exact disjoint_left.mp hd hyb (mem_erase.mpr ⟨mt mem_singleton.mpr hn, hya⟩)
  exact (T.value_eq (A:=A) (B:=B) ⟨ha.1.trans h,ha.2⟩ ⟨hb.1.trans h,hb.2⟩ he).trans
    (T'.value_eq (A:=A) (B:=B) ⟨ha.1.trans h',ha.2⟩ ⟨hb.1.trans h',hb.2⟩ he).symm

namespace Lift

variable {G : SimpleGraph α} {P : Finset (Token α f) → End K W}

def home (m : ℕ) (P : Finset (Token α f) → End K W) (i : α) :=
  atom (bag f i i) m P (core i)

theorem home_eq (T : ∀ i j, valid G i j → Tight (bag f i j) m N P)
    {i j x : α} (h : valid G i j) (hx : core x ∈ bag f i j) :
    home m P x = atom (bag f i j) m P (core x) := by
  apply (T x x (.inl rfl)).overlap (D:=insert (core x) (ground α f)) (T i j h)
    (insert_subset (core_first _ _ _) (ground_sub _ _ _))
    (insert_subset hx (ground_sub _ _ _)) _ (mem_insert_self _ _)
  have hh := (T i j h).space
  rw [bag_card] at hh
  rw [card_insert_of_notMem (by simp [ground,fill,core]), ground_card]
  omega

theorem home_model (T : ∀ i j, valid G i j → Tight (bag f i j) m N P)
    {d : ℕ} (hn : N = m*d) : Model G d (home m P) where
  id i := (T i i (.inl rfl)).orth.id _ (core_first _ _ _)
  rank i := by
    have t := T i i (.inl rfl)
    obtain ⟨e,hn',_,hr,_⟩ := t.rigid
    have hed := Nat.eq_of_mul_eq_mul_left t.pos (hn'.symm.trans hn)
    exact (hr _ (core_first _ _ _)).trans hed
  zero i j he hne := by
    have h : valid G i j := .inr ⟨he,hne⟩
    rw [home_eq T h (core_first f i j),home_eq T h (core_second f i j)]
    exact (T i j h).orth.zero _ (core_first _ _ _) _ (core_second _ _ _)
      (by simp [core,he])

theorem fill_zero (T : ∀ i j, valid G i j → Tight (bag f i j) m N P)
    (u i : α) {x : Token α f} (hx : x ∈ ground α f) :
    atom (bag f u u) m P x * home m P i = 0 := by
  have h := T u u (.inl rfl)
  have h₀ := T i i (.inl rfl)
  have h₁ : ({x} : Finset _).card ≤ m := by rw [card_singleton]; exact h.pos
  have h₂ := h.space
  rw [bag_card] at h₂
  have h₃ := card_pos.mpr ⟨x,hx⟩
  obtain ⟨A,ha,hxA⟩ := superset (singleton_subset_iff.mpr hx) h₁
    (by rw [ground_card] at h₃ ⊢; omega)
  have hu : Good (bag f u u) m A := ⟨ha.1.trans (ground_sub _ _ _),ha.2⟩
  have hi : Good (bag f i i) m A := ⟨ha.1.trans (ground_sub _ _ _),ha.2⟩
  have hs : core i ∉ A := fun h' =>
    (show core i ∉ ground α f by simp [ground,fill,core]) (ha.1 h')
  have hu' := ((h.atom_act (ground_sub _ _ _ hx) hu).1 (singleton_subset_iff.mp hxA)).2
  have hi' := ((h₀.atom_act (core_first _ _ _) hi).2 hs).1
  rw [← hu',mul_assoc,home,hi',mul_zero]

variable [Fintype α] [Nonempty α]

theorem extract (T : ∀ i j, valid G i j → Tight (bag f i j) m N P) :
    ∃ d, N = m*d ∧ ∃ r ∈ rankSet K G d, r ≤ 3*d := by
  obtain ⟨u⟩ := (inferInstance : Nonempty α)
  have h := T u u (.inl rfl)
  obtain ⟨d,hn,hw,hr,_⟩ := h.rigid
  rw [bag_card] at hw
  have o := h.orth
  let S := ∑ x ∈ ground α f,atom (bag f u u) m P x
  have hs : rk (1 - S) = 3*d := by
    have hr' := rk_complement (o.sum_rank (ground_sub f u u)).1
    rw [o.sum_const (ground_sub f u u) hr,ground_card,hw,add_mul] at hr'
    exact Nat.add_left_cancel hr'
  refine ⟨d,hn,?_⟩
  rw [← hs]
  apply (home_model T hn).inside
  intro i
  rw [sub_mul,one_mul,sub_eq_self]
  dsimp [S]
  rw [sum_mul]
  exact sum_eq_zero fun _ hx => fill_zero T u i hx

theorem lower_exact (hm : 0 < m) (ht : 2*m < f+3)
    (h : r ∈ rankSet K (graph G f m) N) (he : (f+3)*N = m*r) :
    ∃ d, N = m*d ∧ ∃ a ∈ rankSet K G d, a ≤ 3*d := by
  obtain ⟨A,ha,rfl⟩ := h
  apply extract (P:=read (factor A ha))
  intro i j hij
  exact ⟨at_bag _ (factor_matches A ha) hm hij,hm,by rwa [bag_card],
    by rwa [bag_card,factor_size]⟩

end Lift
end
end RankGap.Kneser
