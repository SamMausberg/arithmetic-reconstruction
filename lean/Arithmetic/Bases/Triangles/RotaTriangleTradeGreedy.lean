import Arithmetic.Bases.Triangles.RotaTriangleTradeChoice

/-! # Greedily reserve all six moving lines per target -/
noncomputable section
namespace Rota.Triangle.Trade
open Set
open scoped Classical
variable {G τ : Type*} [Group G]

structure Valid (K : ℕ) (P₀ : Set (Tri G)) (T : τ → Tri G) (κ : τ → Fin 3)
    (F : Set τ) (Q : τ → G) : Prop where
  good : ∀ t ∈ F, (site T κ t).Good (Q t)
  avoid : ∀ t ∈ F, Disjoint (Set.range ((site T κ t).helper (Q t))) (base T κ P₀)
  separate : ∀ t ∈ F, ∀ u ∈ F, t ≠ u →
    Disjoint (Set.range ((site T κ t).helper (Q t))) (Set.range ((site T κ u).helper (Q u)))
  bound : ∀ i x, (free T κ F Q i x).ncard ≤ K

variable {K : ℕ} {P₀ : Set (Tri G)} {T : τ → Tri G} {κ : τ → Fin 3}
    {F : Set τ} {Q : τ → G} {t : τ} {q : G}

namespace Valid

lemma empty : Valid K P₀ T κ ∅ (fun _ => 1) := by
  constructor
  · simp
  · simp
  · simp
  · simp [free]

variable [Fintype τ]

lemma extend (A : Valid K P₀ T κ F Q) (ht : t ∉ F) (ok : (site T κ t).Good q)
    (safe : Disjoint (Set.range ((site T κ t).helper q)) (booked T κ F Q P₀))
    (light : ∀ l i, i ≠ (site T κ t).fixed l →
      (site T κ t).helper q l i ∉ heavy T κ F Q K i) :
    ∃ Q', Valid K P₀ T κ (insert t F) Q' := by
  let Q' (u : τ) := if u = t then q else Q u
  have qt : Q' t = q := if_pos rfl
  have qu (u : τ) (hu : u ∈ F) : Q' u = Q u := if_neg (fun e : u = t => ht (e ▸ hu))
  have s (u : τ) (hu : u ∈ F) :
      Disjoint (Set.range ((site T κ t).helper (Q' t)))
        (Set.range ((site T κ u).helper (Q' u))) := by
    rw [qt,qu u hu]
    exact safe.mono_right (fun p hp =>
      .inr (Set.mem_iUnion.2 ⟨u,Set.mem_iUnion.2 ⟨hu,hp⟩⟩))
  refine ⟨Q',?_,?_,?_,?_⟩
  · rintro u (rfl | hu)
    · rw [qt]
      exact ok
    rw [qu u hu]
    exact A.good u hu
  · rintro u (rfl | hu)
    · rw [qt]
      exact safe.mono_right Set.subset_union_left
    rw [qu u hu]
    exact A.avoid u hu
  · rintro u hu v hv ne
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact (ne rfl).elim
      exact s v hv
    rcases hv with rfl | hv
    · exact (s u hu).symm
    rw [qu u hu,qu v hv]
    exact A.separate u hu v hv ne
  · intro i x
    have classify (u : τ) (hu : u ∈ free T κ (insert t F) Q' i x) :
        (u = t ∧ x ∉ heavy T κ F Q K i) ∨ u ∈ free T κ F Q i x := by
      obtain ⟨hu,l,hi,e⟩ := hu
      rcases hu with rfl | hu
      · rw [qt] at e
        exact .inl ⟨rfl,e ▸ light l i hi⟩
      rw [qu u hu] at e
      exact .inr ⟨hu,l,hi,e⟩
    by_cases hx : x ∈ heavy T κ F Q K i
    · have sub : free T κ (insert t F) Q' i x ⊆ free T κ F Q i x := by
        intro u hu
        exact (classify u hu).resolve_left (fun h => h.2 hx)
      exact (Set.ncard_le_ncard sub).trans (A.bound i x)
    have sub : free T κ (insert t F) Q' i x ⊆ insert t (free T κ F Q i x) := by
      intro u hu
      exact (classify u hu).imp And.left id
    have lt : (free T κ F Q i x).ncard < K := Nat.lt_of_not_le hx
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans lt)

end Valid

variable [Fintype τ] [Fintype G]

theorem greedy (h : Ready K P₀ T κ) {χ : G → Bool} (sign : Signed χ)
    (small : 10 * Nat.card τ ≤ K^2) (lo : 100 ≤ K) (hi : 1200*K ≤ Fintype.card G)
    (F : Set τ) : ∃ Q, Valid K P₀ T κ F Q := by
  induction F, Set.toFinite F using Set.Finite.induction_on with
  | empty => exact ⟨_,Valid.empty⟩
  | @insert t F ht _ ih =>
    obtain ⟨Q,A⟩ := ih
    obtain ⟨q,ok,safe,light⟩ := (site T κ t).choose (booked T κ F Q P₀)
      (heavy T κ F Q K) sign (h.off t) lo hi (booked_card F Q h A.bound)
      (heavy_card T κ F Q small lo)
    exact A.extend ht ok safe light

end Rota.Triangle.Trade
