import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! Pairwise extension for simultaneous observations. A group of observer
requirements may contain arbitrarily many literal tests. -/
namespace PairExtension

def most (x y z : Bool) : Bool := (x && y) || (x && z) || (y && z)

def maj {J : Type*} (x y z : J → Bool) : J → Bool := fun j => most (x j) (y j) (z j)

def Closed {J : Type*} (R : (J → Bool) → Prop) : Prop :=
  ∀ x y z, R x → R y → R z → R (maj x y z)

def accepts {J : Type*} (U : J → Bool → Prop) (x : J → Bool) : Prop :=
  ∀ j v, U j v → x j = v

def PairwisePossible {J I : Type*} (R : (J → Bool) → Prop)
    (U : I → J → Bool → Prop) : Prop :=
  ∀ i k, ∃ x, R x ∧ accepts (U i) x ∧ accepts (U k) x

private theorem survives {x y z v : Bool}
    (h : (x = v ∧ y = v) ∨ (y = v ∧ z = v) ∨ (x = v ∧ z = v)) :
    most x y z = v := by
  unfold most
  decide +revert

private theorem pair_from_three {J : Type*} (x y z : J → Bool) (i j : J) :
    (maj x y z i = x i ∧ maj x y z j = x j) ∨
    (maj x y z i = y i ∧ maj x y z j = y j) ∨
    (maj x y z i = z i ∧ maj x y z j = z j) := by
  have t : ∀ a b c d e f : Bool,
      (most a b c = a ∧ most d e f = d) ∨ (most a b c = b ∧ most d e f = e) ∨
      (most a b c = c ∧ most d e f = f) := by decide
  exact t (x i) (y i) (z i) (x j) (y j) (z j)

/-- Arbitrary unary and binary constraints are preserved by majority. -/
theorem binary_closed {J : Type*} (P : J → J → Bool → Bool → Prop) :
    Closed (fun x => ∀ i j, P i j (x i) (x j)) := by
  intro x y z hx hy hz i j
  rcases pair_from_three x y z i j with h | h | h <;> rw [h.1,h.2]
  · exact hx i j
  · exact hy i j
  · exact hz i j

/-- A complete list of groups has a common witness if each pair does. -/
theorem extend {J I : Type*} [Fintype I] [Nonempty I]
    {R : (J → Bool) → Prop} (hc : Closed R) (U : I → J → Bool → Prop)
    (hp : PairwisePossible R U) : ∃ x, R x ∧ ∀ i, accepts (U i) x := by
  classical
  have partials (s : Finset I) : ∃ x, R x ∧ ∀ i ∈ s, accepts (U i) x := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hs : s.card ≤ 2
      · by_cases he : s.Nonempty
        · obtain ⟨a,ha⟩ := he
          have h1 : (s.erase a).card ≤ 1 := by
            rw [Finset.card_erase_of_mem ha]
            omega
          obtain ⟨b,hb⟩ := Finset.card_le_one_iff_subset_singleton.mp h1
          obtain ⟨x,hx,hu,hv⟩ := hp a b
          refine ⟨x, hx, ?_⟩
          intro i hi
          by_cases e : i = a
          · exact e.symm ▸ hu
          · have e' := Finset.mem_singleton.mp (hb (Finset.mem_erase.mpr ⟨e,hi⟩))
            exact e'.symm ▸ hv
        · obtain ⟨a⟩ := ‹Nonempty I›
          obtain ⟨x,hx,_⟩ := hp a a
          exact ⟨x,hx,fun i hi => False.elim (he ⟨i,hi⟩)⟩
      obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ :=
        Finset.two_lt_card_iff.mp (lt_of_not_ge hs)
      obtain ⟨x,hx,hU⟩ := ih _ (Finset.erase_ssubset ha)
      obtain ⟨y,hy,hV⟩ := ih _ (Finset.erase_ssubset hb)
      obtain ⟨z,hz,hW⟩ := ih _ (Finset.erase_ssubset hc')
      refine ⟨maj x y z,hc x y z hx hy hz,?_⟩
      intro i hi j v hv
      apply survives
      by_cases e : i = a
      · subst i
        exact Or.inr (Or.inl ⟨hV a (Finset.mem_erase.mpr ⟨hab,ha⟩) j v hv,
          hW a (Finset.mem_erase.mpr ⟨hac,ha⟩) j v hv⟩)
      have u := hU i (Finset.mem_erase.mpr ⟨e,hi⟩) j v hv
      by_cases f : i = b
      · subst i
        exact Or.inr (Or.inr ⟨u,hW b (Finset.mem_erase.mpr ⟨hbc,hb⟩) j v hv⟩)
      exact Or.inl ⟨u,hV i (Finset.mem_erase.mpr ⟨f,hi⟩) j v hv⟩
  obtain ⟨x,hx,h⟩ := partials Finset.univ
  exact ⟨x,hx,fun i => h i (Finset.mem_univ _)⟩

/-- Even for a space with no Boolean constraint presentation given, pairwise
extension of literal observations characterizes majority closure. -/
theorem closed_iff {J : Type*} [Fintype J] [Nonempty J] (R : (J → Bool) → Prop) :
    Closed R ↔ ∀ t : J → Bool,
      (∀ i j, ∃ x, R x ∧ t i = x i ∧ t j = x j) → R t := by
  constructor
  · intro hc t h
    let U : J → J → Bool → Prop := fun i j v => j = i ∧ t j = v
    have hp : PairwisePossible R U := by
      intro i j
      obtain ⟨x,hx,hi,hj⟩ := h i j
      exact ⟨x,hx,fun z v h' => (h'.1.symm ▸ hi : t z = x z).symm.trans h'.2,
        fun z v h' => (h'.1.symm ▸ hj : t z = x z).symm.trans h'.2⟩
    obtain ⟨x,hx,hu⟩ := extend hc U hp
    have : x = t := funext (fun j => hu j j _ ⟨rfl,rfl⟩)
    exact this ▸ hx
  · intro h x y z hx hy hz
    apply h
    intro i j
    rcases pair_from_three x y z i j with u | v | w
    · exact ⟨x,hx,u⟩
    · exact ⟨y,hy,v⟩
    · exact ⟨z,hz,w⟩

/-- Exceptional candidates may require many bits at once. Given the binary
conditions among candidates, one vertex per colour and compatibility on all
pairs suffice to guarantee a simultaneous extension on the ordinary bits. -/
theorem clique_iff {J I A : Type*} [Fintype I] [Nonempty I]
    {R : (J → Bool) → Prop} (hc : Closed R) (U : I → A → J → Bool → Prop)
    (ok : I → A → I → A → Prop) :
    (∃ f : I → A, (∀ i k, ok i (f i) k (f k)) ∧
        ∃ x, R x ∧ ∀ i, accepts (U i (f i)) x) ↔
    ∃ f : I → A, ∀ i k, ok i (f i) k (f k) ∧
         ∃ x, R x ∧ accepts (U i (f i)) x ∧ accepts (U k (f k)) x := by
  constructor
  · rintro ⟨f,h,x,hx,hu⟩
    exact ⟨f,fun i k => ⟨h i k,x,hx,hu i,hu k⟩⟩
  · rintro ⟨f,h⟩
    exact ⟨f,fun i k => (h i k).1,
      extend hc (fun i => U i (f i)) (fun i k => (h i k).2)⟩

end PairExtension
