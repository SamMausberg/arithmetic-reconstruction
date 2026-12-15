import Arithmetic.Bases.Triangles.RotaTrianglePlaceChoice

/-! Updating a reference set when placing one vertex. -/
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

def put (f : α → G) (a : α) (z : G) (v : α) := if v = a then z else f v
def turn (H : Positive α τ) (κ : τ → Fin 3) (a : α) (t : τ) :=
  if t ∈ H.incident a then H.color a + 1 else κ t

def more (i : Fin 3) (r c z : G) (A B : Prop) : Set (Tri G) :=
  {p | (A ∧ p = ref i z r) ∨ (B ∧ p = ref (i+2) c z) ∨
      (A ∧ B ∧ p = ref (i+2) (third z r) (third r c))}

def pieces (i : Fin 3) (r c z : G) (A B : Prop) : Set (Tri G) :=
  {p | A ∧ B ∧ p = ref (i+1) r c} ∪ more i r c z A B

def reserve (H : Positive α τ) (S : Set α) (f : α → G) (R : τ → Set (Tri G))
    (a : α) (z : G) (t : τ) : Set (Tri G) :=
  if t ∈ H.incident a then pieces (H.color a) (f (H.edge t (H.color a+1)))
    (f (H.edge t (H.color a+2))) z (H.edge t (H.color a+1) ∈ S) (H.edge t (H.color a+2) ∈ S)
  else R t

lemma pieces_sub (i : Fin 3) (r c z : G) (A B : Prop) :
    pieces i r c z A B ⊆ roots (i+1) r c z := by
  intro p h
  simp only [pieces,more,mem_union,mem_setOf] at h
  simp only [roots,inc_inc,inc_dec,mem_insert_iff,mem_singleton_iff]
  tauto

lemma pieces_full (i : Fin 3) (r c z : G) (A B : Prop) (ha : A) (hb : B) :
    roots (i+1) r c z ⊆ pieces i r c z A B := by
  intro p h
  simp only [roots,inc_inc,inc_dec,mem_insert_iff,mem_singleton_iff] at h
  simp only [pieces,more,mem_union,mem_setOf]
  tauto

lemma size_roots (i : Fin 3) (r c z : G) : (roots i r c z).ncard ≤ 4 :=
  (ncard_insert_le _ _).trans (Nat.add_le_add_right
    ((ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((ncard_insert_le _ _).trans (by simp)) 1)) 1)

lemma col_ne_r (t : τ) : H.edge t (ι₀+1) ≠ a := by
  intro h
  have e := H.proper t (ι₀+1)
  rw [h] at e
  exact (show ∀ i : Fin 3, i ≠ i+1 by decide) ι₀ e

lemma col_ne_c (t : τ) : H.edge t (ι₀+2) ≠ a := by
  intro h
  have e := H.proper t (ι₀+2)
  rw [h] at e
  exact (show ∀ i : Fin 3, i ≠ i+2 by decide) ι₀ e

lemma not_hit {t : τ} (ht : t ∉ H.incident a) (j : Fin 3) : H.edge t j ≠ a := by
  intro e
  have he := H.proper t j
  rw [e] at he
  apply ht
  show H.edge t ι₀ = a
  rw [he,e]

lemma Good.update_pair (h : Good H S f R κ P₀ K) (z : G)
    (t : τ) (j : Fin 3) (hj : H.edge t j ∈ insert a S) (hk : H.edge t (j+1) ∈ insert a S) :
    ref j (put f a z (H.edge t j)) (put f a z (H.edge t (j+1))) ∈ reserve H S f R a z t := by
  by_cases ht : t ∈ H.incident a
  · rw [reserve,if_pos ht]
    have hi : H.edge t ι₀ = a := ht
    have hr : H.edge t (ι₀+1) ≠ a := col_ne_r _
    have hc : H.edge t (ι₀+2) ≠ a := col_ne_c _
    rcases cases3 ι₀ j with hj'|hj'|hj' <;> subst j
    · rw [hi,put,if_pos rfl,put,if_neg hr]
      exact Or.inr (Or.inl ⟨(mem_insert_iff.mp hk).resolve_left hr,rfl⟩)
    · rw [inc_inc] at hk ⊢
      rw [put,if_neg hr,put,if_neg hc]
      exact Or.inl ⟨(mem_insert_iff.mp hj).resolve_left hr,
        (mem_insert_iff.mp hk).resolve_left hc,rfl⟩
    rw [dec_inc,hi,put,if_neg hc,put,if_pos rfl]
    exact Or.inr (Or.inr (Or.inl ⟨(mem_insert_iff.mp hj).resolve_left hc,rfl⟩))
  rw [reserve,if_neg ht,put,if_neg (not_hit ht j),put,if_neg (not_hit ht _)]
  exact h.pair t j ((mem_insert_iff.mp hj).resolve_left (not_hit ht _))
    ((mem_insert_iff.mp hk).resolve_left (not_hit ht _))

lemma Good.update_full (h : Good H S f R κ P₀ K) (hz : Fresh H S f R P₀ K a z)
    (t : τ) (ht : ∀ j, H.edge t j ∈ insert a S) :
    H.targets (put f a z) t (turn H κ a t+2) ≠
      third (H.targets (put f a z) t (turn H κ a t)) (H.targets (put f a z) t (turn H κ a t+1)) ∧
    rootSet (H.targets (put f a z)) (turn H κ a) t ⊆ reserve H S f R a z t := by
  by_cases hi : t ∈ H.incident a
  · have he : H.edge t ι₀ = a := hi
    have hr : H.edge t (ι₀+1) ≠ a := col_ne_r _
    have hc : H.edge t (ι₀+2) ≠ a := col_ne_c _
    simp only [rootSet,targets,turn,reserve,if_pos hi,inc_inc,inc_dec,put,he,
      if_neg hr,if_neg hc]
    exact ⟨hz.cross t hi t hi,pieces_full _ _ _ _ _ _
      ((mem_insert_iff.mp (ht _)).resolve_left hr) ((mem_insert_iff.mp (ht _)).resolve_left hc)⟩
  have hh : ∀ i, H.edge t i ∈ S := fun i => (mem_insert_iff.mp (ht i)).resolve_left (not_hit hi i)
  simpa only [rootSet,targets,turn,reserve,if_neg hi,put,if_neg (not_hit hi _)] using h.full t hh

variable [Fintype G]

lemma Good.update_small (h : Good H S f R κ P₀ K) (a : α) (z : G) (t : τ) :
    (reserve H S f R a z t).ncard ≤ 4 := by
  unfold reserve
  split
  · exact (ncard_le_ncard (pieces_sub ..)).trans (size_roots ..)
  exact h.small t

end Positive.Place
end Rota.Triangle
