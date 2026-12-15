import Arithmetic.Bases.Prefix.DeltaFour

/-! Matching a three-element basis to three distinct rank-two flats. -/
noncomputable section
open Set
namespace Rota.Delta

variable {α : Type*} {X A B C : Set α}

lemma triple_perm_left (a b c : α) : ({a,b,c} : Set α) = {b,a,c} := by
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

lemma triple_perm_right (a b c : α) : ({a,b,c} : Set α) = {a,c,b} := by
  rw [pair_comm b c]

lemma triple_cycle (a b c : α) : ({a,b,c} : Set α) = {b,c,a} := by
  rw [triple_perm_left a b c,triple_perm_right b a c]

lemma triple_cycle' (a b c : α) : ({a,b,c} : Set α) = {c,a,b} := by
  exact (triple_cycle c a b).symm

/-- A concrete three-set Hall lemma in terms of the forbidden sets. -/
theorem triple_avoid (h : X.ncard = 3)
    (hA : ∃ x ∈ X, x ∉ A) (hB : ∃ x ∈ X, x ∉ B) (hC : ∃ x ∈ X, x ∉ C)
    (hAB : ∀ x ∈ X, ∀ y ∈ X, x ∈ A → x ∈ B → y ∈ A → y ∈ B → x = y)
    (hBC : ∀ x ∈ X, ∀ y ∈ X, x ∈ B → x ∈ C → y ∈ B → y ∈ C → x = y)
    (hCA : ∀ x ∈ X, ∀ y ∈ X, x ∈ C → x ∈ A → y ∈ C → y ∈ A → x = y)
    (hABC : ∀ x ∈ X, x ∈ A → x ∈ B → x ∈ C → False) :
    ∃ a b c, X = {a,b,c} ∧ a ∉ A ∧ b ∉ B ∧ c ∉ C := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := ncard_eq_three.mp h
  have ha : a ∈ ({a,b,c} : Set α) := by simp
  have hb : b ∈ ({a,b,c} : Set α) := by simp
  have hc : c ∈ ({a,b,c} : Set α) := by simp
  by_contra! hno
  have h₁ := hno a b c rfl
  have h₂ := hno a c b (triple_perm_right a b c)
  have h₃ := hno b a c (triple_perm_left a b c)
  have h₄ := hno b c a (triple_cycle a b c)
  have h₅ := hno c a b (triple_cycle' a b c)
  have h₆ := hno c b a ((triple_cycle' a b c).trans (triple_perm_right c a b))
  simp only [mem_insert_iff,mem_singleton_iff] at hA hB hC
  have h₇ := hAB a ha b hb
  have h₈ := hAB b hb c hc
  have h₉ := hAB a ha c hc
  have h₁₀ := hBC a ha b hb
  have h₁₁ := hBC b hb c hc
  have h₁₂ := hBC a ha c hc
  have h₁₃ := hCA a ha b hb
  have h₁₄ := hCA b hb c hc
  have h₁₅ := hCA a ha c hc
  have h₁₆ := hABC a ha
  have h₁₇ := hABC b hb
  have h₁₈ := hABC c hc
  clear hno hAB hBC hCA hABC
  grind +splitImp (splits := 30)

namespace Rank
variable (R : Rank α) {x y z a b c : α}

/-- Three independent labels. -/
def Tri (R : Rank α) (x y z : α) : Prop := R {x,y,z} = 3

namespace Tri

variable {R : Rank α}

lemma left (h : R.Tri x y z) : R.Tri y x z := by
  unfold Tri at *
  rw [triple_perm_left] at h
  exact h

lemma right (h : R.Tri x y z) : R.Tri x z y := by
  unfold Tri at *
  rw [triple_perm_right] at h
  exact h

lemma rot (h : R.Tri x y z) : R.Tri y z x := h.left.right

lemma snd (h : R.Tri x y z) : R {y,z} = 2 := by
  have h₁ := R.insert_le {y,z} x
  have h₂ := R.pair y z
  unfold Tri at h
  omega

lemma fst (h : R.Tri x y z) : R {x,y} = 2 := h.rot.rot.snd

lemma live (h : R.Tri x y z) : x ∈ R.live := (R.pair_live h.fst).1

lemma out (h : R.Tri x y z) : x ∉ R.cl {y,z} := by
  have h₂ := h.snd
  unfold Tri at h
  change R {x,y,z} ≠ R {y,z}
  omega

lemma joint (h : R.Tri x y z) (D : Set α) (hy : y ∈ D) :
    3 ≤ R ({x,z} ∪ D) := by
  have hs : {x,y,z} ⊆ ({x,z} : Set α) ∪ D := by
    rw [insert_subset_iff,pair_subset_iff]
    exact ⟨Or.inl (by simp),Or.inr hy,Or.inl (by simp)⟩
  exact h ▸ R.mono hs

end Tri

lemma tri_of_out (h : R {y,z} = 2) (hx : x ∉ R.cl {y,z}) :
    R.Tri x y z := by
  have h₁ := R.insert_le {y,z} x
  have h₂ := R.mono (subset_insert x {y,z})
  change R {x,y,z} ≠ R {y,z} at hx
  unfold Tri
  omega

variable [Finite α]

lemma plane_meet (hA : R A = 2) (hB : R B = 2) (hAB : 3 ≤ R (A ∪ B)) :
    R (R.cl A ∩ R.cl B) ≤ 1 := by
  have hs := R.sub (R.cl A) (R.cl B)
  have hu := R.mono (union_subset_union (R.subset_cl A) (R.subset_cl B))
  rw [R.cl_rank,R.cl_rank] at hs
  omega

lemma plane_meet_unique (hi : R X = X.ncard)
    (hA : R A = 2) (hB : R B = 2) (hAB : 3 ≤ R (A ∪ B))
    (x : α) (hx : x ∈ X) (y : α) (hy : y ∈ X) (hax : x ∈ R.cl A)
    (hbx : x ∈ R.cl B) (hay : y ∈ R.cl A) (hby : y ∈ R.cl B) : x = y := by
  by_contra hn
  have hh := R.subrank hi (pair_subset_iff.mpr ⟨hx,hy⟩)
  rw [ncard_pair hn] at hh
  have hm := R.mono (show {x,y} ⊆ R.cl A ∩ R.cl B from
    pair_subset_iff.mpr ⟨⟨hax,hbx⟩,⟨hay,hby⟩⟩)
  have := R.plane_meet hA hB hAB
  omega

lemma plane_parallel (hA : R A = 2) (hB : R B = 2) (hAB : 3 ≤ R (A ∪ B))
    (hx : x ∈ R.cl A ∩ R.cl B) (hy : y ∈ R.cl A ∩ R.cl B)
    (hl : y ∈ R.live) : x ∈ R.cl {y} := by
  by_contra hn
  have hp := R.ind_pair_iff.mpr ⟨hl,hn⟩
  have hm := R.mono (pair_subset_iff.mpr ⟨hy,hx⟩)
  have := R.plane_meet hA hB hAB
  omega

lemma plane_avoid (hX : R X = 3) (hi : R X = X.ncard)
    (hA : R A = 2) (hB : R B = 2) (hC : R C = 2)
    (hAB : 3 ≤ R (A ∪ B)) (hBC : 3 ≤ R (B ∪ C)) (hCA : 3 ≤ R (C ∪ A))
    (h₀ : ∀ x ∈ X, x ∈ R.cl A → x ∈ R.cl B → x ∈ R.cl C → False) :
    ∃ a b c, X = {a,b,c} ∧ a ∉ R.cl A ∧ b ∉ R.cl B ∧ c ∉ R.cl C := by
  exact triple_avoid (hi.symm.trans hX) (R.exists_outside (by omega))
    (R.exists_outside (by omega)) (R.exists_outside (by omega))
    (R.plane_meet_unique hi hA hB hAB) (R.plane_meet_unique hi hB hC hBC)
    (R.plane_meet_unique hi hC hA hCA) h₀

lemma point_in_closed (hx : x ∈ R.cl A) : R.cl {x} ⊆ R.cl A :=
  (R.cl_mono (singleton_subset_iff.mpr hx)).trans (R.cl_closed _).subset

lemma common_impossible (h : R.Tri a b c) (hl : x ∈ R.live)
    (h₁ : x ∈ R.cl {a,b}) (h₂ : x ∈ R.cl {b,c}) (h₃ : x ∈ R.cl {c,a}) : False := by
  have hi := h.right.joint {b,c} (by simp)
  have hm := R.plane_parallel h.fst h.snd hi
    (x := b) (y := x)
    ⟨R.subset_cl _ (by simp),R.subset_cl _ (by simp)⟩ ⟨h₁,h₂⟩ hl
  exact h.rot.out (R.point_in_closed h₃ hm)

lemma triple_initial (hX : R X = 3) (hi : R X = X.ncard)
    (h : R.Tri a b c) :
    ∃ x y z, X = {x,y,z} ∧ R.Tri a b x ∧ R.Tri b c y ∧ R.Tri c a z := by
  have h₀ : ∀ x ∈ X, x ∈ R.cl {a,b} → x ∈ R.cl {b,c} → x ∈ R.cl {c,a} → False := by
    intro w hw
    have hl : w ∈ R.live := by simpa using R.subrank hi (singleton_subset_iff.mpr hw)
    exact R.common_impossible h hl
  obtain ⟨x,y,z,he,ha,hb,hc⟩ := R.plane_avoid hX hi h.fst h.snd h.rot.snd
    (h.right.joint {b,c} (by simp)) (h.rot.right.joint {c,a} (by simp))
    (h.rot.rot.right.joint {a,b} (by simp)) h₀
  exact ⟨x,y,z,he,(R.tri_of_out h.fst ha).rot,(R.tri_of_out h.snd hb).rot,
    (R.tri_of_out h.rot.snd hc).rot⟩

end Rank
end Rota.Delta
