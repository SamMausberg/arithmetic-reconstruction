import Arithmetic.Bases.Triangles.RotaTriangleTradeLines
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting helper reservations

At a vertex count targets meeting it on a moving coordinate, with at most
one charge per target. A fixed coordinate always hits one of the roots.
Thus a vertex with at most K moving charges has at most
12K + 6(12K+K) reserved triangles through it.
-/
noncomputable section
namespace Rota.Triangle.Trade
open Set
open scoped Classical

section Counting
variable {α β : Type*}

lemma range_card (n : ℕ) (f : Fin n → α) : (Set.range f).ncard ≤ n := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (f:=f) (s:=Set.univ)).trans (by rw [Set.ncard_univ,Nat.card_fin])

lemma union_card {m n : ℕ} (A : Fin m → Set α) (h : ∀ j, (A j).ncard ≤ n) :
    (⋃ j, A j).ncard ≤ m*n := by
  refine (Set.ncard_iUnion_le_of_fintype A).trans ?_
  calc
    _ ≤ ∑ _j : Fin m, n := Finset.sum_le_sum (fun j _ => h j)
    _ = m*n := by simp [Finset.sum_const]

lemma count_set [Fintype α] (P : α → Prop) :
    {a | P a}.ncard = ∑ a, if P a then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_setOf,Finset.card_filter]

lemma count_pairs [Fintype α] [Fintype β] (R : α → β → Prop) :
    ∑ a, {b | R a b}.ncard = ∑ b, {a | R a b}.ncard := by
  simp only [count_set]
  rw [Finset.sum_comm]

end Counting

variable {G τ : Type*} [Group G] (T : τ → Tri G) (κ : τ → Fin 3)
    (F : Set τ) (Q : τ → G)

def free (i : Fin 3) (x : G) : Set τ :=
  {t | t ∈ F ∧ ∃ l, i ≠ (site T κ t).fixed l ∧ (site T κ t).helper (Q t) l i = x}

def heavy (K : ℕ) (i : Fin 3) : Set G :=
  {x | K ≤ (free T κ F Q i x).ncard}

def base (P₀ : Set (Tri G)) := P₀ ∪ ⋃ t, rootSet T κ t

def booked (P₀ : Set (Tri G)) :=
  base T κ P₀ ∪ ⋃ t ∈ F, Set.range ((site T κ t).helper (Q t))

def rooted (i : Fin 3) (x : G) : Set τ :=
  {t | ∃ p ∈ rootSet T κ t, p i = x}

variable [Fintype G] [Fintype τ]

lemma free_card (i : Fin 3) :
    ∑ x, (free T κ F Q i x).ncard ≤ 6 * Nat.card τ := by
  unfold free
  rw [count_pairs (fun x t => t ∈ F ∧ ∃ l, i ≠ (site T κ t).fixed l ∧
      (site T κ t).helper (Q t) l i = x)]
  refine le_trans (b:=∑ _t : τ, 6) ?_ ?_
  · apply Finset.sum_le_sum
    intro t _
    refine le_trans (Set.ncard_le_ncard ?_)
      (range_card 6 (fun l => (site T κ t).helper (Q t) l i))
    rintro x ⟨_,l,_,e⟩
    exact ⟨l,e⟩
  simp [Nat.card_eq_fintype_card,Nat.mul_comm]

lemma heavy_card {K : ℕ} (small : 10 * Nat.card τ ≤ K^2) (lo : 100 ≤ K)
    (i : Fin 3) : (heavy T κ F Q K i).ncard ≤ K := by
  apply Nat.le_of_mul_le_mul_left (c:=K) _ (by omega)
  calc
    K * (heavy T κ F Q K i).ncard =
        ∑ x, K * (if K ≤ (free T κ F Q i x).ncard then 1 else 0) := by
          rw [heavy,count_set,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : K ≤ (free T κ F Q i x).ncard <;> simp [hx]
    _ ≤ ∑ x, (free T κ F Q i x).ncard := by
          apply Finset.sum_le_sum
          intro x _
          split
          · simpa
          simp
    _ ≤ 6 * Nat.card τ := free_card T κ F Q i
    _ ≤ K * K := by rw [sq] at small; omega

variable {T κ} {K : ℕ} {P₀ : Set (Tri G)}

omit [Fintype τ] in
lemma rooted_card (h : Ready K P₀ T κ) (i : Fin 3) (x : G) :
    (rooted T κ i x).ncard ≤ 12*K := by
  let f (t : τ) : Tri G := if ht : t ∈ rooted T κ i x then ht.choose else T t
  have hf (t : τ) (ht : t ∈ rooted T κ i x) :
      f t ∈ rootSet T κ t ∧ f t i = x := by
    rw [show f t = ht.choose from dif_pos ht]
    exact ht.choose_spec
  refine le_trans (Set.ncard_le_ncard_of_injOn f ?_ ?_) (h.bound i x)
  · intro t ht
    exact ⟨.inr (Set.mem_iUnion.2 ⟨t,(hf t ht).1⟩),(hf t ht).2⟩
  · intro t ht u hu e
    by_contra htu
    exact Set.disjoint_left.1 (h.disjoint htu) (hf t ht).1 (e.symm ▸ (hf u hu).1)

lemma booked_card (h : Ready K P₀ T κ)
    (bound : ∀ i x, (free T κ F Q i x).ncard ≤ K) (i : Fin 3) (x : G) :
    {p ∈ booked T κ F Q P₀ | p i = x}.ncard ≤ 90*K := by
  let U := free T κ F Q i x ∪ rooted T κ i x
  let f (z : τ × Fin 6) := (site T κ z.1).helper (Q z.1) z.2
  have le : U.ncard ≤ 13*K := by
    exact (Set.ncard_union_le _ _).trans ((Nat.add_le_add (bound i x)
      (rooted_card h i x)).trans (by omega))
  have sub : {p ∈ booked T κ F Q P₀ | p i = x} ⊆
      {p ∈ base T κ P₀ | p i = x} ∪ f '' (U ×ˢ Set.univ) := by
    rintro p ⟨hp | hp,e⟩
    · exact .inl ⟨hp,e⟩
    obtain ⟨t,ht⟩ := Set.mem_iUnion.1 hp
    obtain ⟨htF,ht⟩ := Set.mem_iUnion.1 ht
    obtain ⟨l,rfl⟩ := ht
    refine .inr ⟨(t,l),⟨?_,Set.mem_univ _⟩,rfl⟩
    by_cases hi : i = (site T κ t).fixed l
    · obtain ⟨p,hp,he⟩ := (site T κ t).fixed_root l
      refine .inr ⟨p,hp,?_⟩
      rw [hi,← he (Q t),← hi]
      exact e
    exact .inl ⟨htF,l,hi,e⟩
  refine (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans ?_)
  refine (Nat.add_le_add (h.bound i x) Set.ncard_image_le).trans ?_
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_fin]
  omega

end Rota.Triangle.Trade
