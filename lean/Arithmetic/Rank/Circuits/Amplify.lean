import Arithmetic.Rank.Circuits.AmplifyLower

/-!
Exact matching upper bound by adjoining a single common space to all
objective tests, and the resulting finite-block profile theorem.
-/

namespace RankGap.Transfer

open Module Graph922 Vertex

noncomputable section

variable {α ι J K V W U S : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
  [AddCommGroup S] [Module K S]

def rebase (v : Vertex K U W) (e : V ≃ₗ[K] U) : Vertex K V W where
  Q := v.Q ∘ₗ e.toLinearMap
  L := e.symm.toLinearMap ∘ₗ v.L
  diag := by intro x; simp [v.diag]

theorem rebase_sub (v : Vertex K U W) (e : V ≃ₗ[K] U) :
    v.contains (rebase v e) := by
  constructor <;> intro x <;> simp [rebase, Vertex.P, v.diag]

namespace Joint

abbrev World (J W S : Type*) := (J → W) × S

variable [DecidableEq J]

variable (S) in
def localCopy (i : J) (v : Vertex K V W) : Vertex K V (World J W S) where
  Q := ((coordinate K W i).Q ∘ₗ v.Q).prod 0
  L := v.L ∘ₗ (coordinate K W i).L ∘ₗ (LinearMap.fst K (J → W) S)
  diag := by
    intro x
    change v.L ((Pi.single i (v.Q x) : J → W) i) = x
    rw [Pi.single_eq_same,v.diag]

variable (S) in
def shared (i : J) (v : Vertex K U W) : Vertex K (U × S) (World J W S) where
  Q := ((coordinate K W i).Q ∘ₗ v.Q).prodMap LinearMap.id
  L := (v.L ∘ₗ (coordinate K W i).L).prodMap LinearMap.id
  diag := by
    rintro ⟨x,y⟩
    change (v.L ((Pi.single i (v.Q x) : J → W) i),y) = (x,y)
    rw [Pi.single_eq_same,v.diag]

theorem local_zero (S : Type*) [AddCommGroup S] [Module K S]
    (a b : Vertex K V W) (i j : J) (h : i ≠ j ∨ a.forbids b) :
    (localCopy S i a).forbids (localCopy S j b) := by
  intro x
  change a.L ((Pi.single j (b.Q x) : J → W) i) = 0
  by_cases ne : i = j
  · subst j
    rw [Pi.single_eq_same]
    exact (h.resolve_left (not_not.mpr rfl)) _
  · rw [Pi.single_eq_of_ne ne,map_zero]

theorem shared_zero (S : Type*) [AddCommGroup S] [Module K S]
    (a : Vertex K V W) (b : Vertex K U W) (i j : J) (h : i ≠ j ∨ a.zeroPair b) :
    (localCopy S i a).zeroPair (shared S j b) := by
  constructor
  · rintro ⟨x,y⟩
    change a.L ((Pi.single j (b.Q x) : J → W) i) = 0
    by_cases ne : i = j
    · subst j
      rw [Pi.single_eq_same]
      exact (h.resolve_left (not_not.mpr rfl)).1 _
    · rw [Pi.single_eq_of_ne ne,map_zero]
  · intro x
    change (b.L ((Pi.single i (a.Q x) : J → W) j),(0 : S)) = (0,0)
    by_cases ne : i = j
    · subst j
      rw [Pi.single_eq_same,(h.resolve_left (not_not.mpr rfl)).2]
    · rw [Pi.single_eq_of_ne (Ne.symm ne),map_zero]

variable [DecidableEq ι]

def upper (v : α → Vertex K V W) (u : Vertex K U W)
    (e : (ι → V) ≃ₗ[K] (U × S)) : Joint J α ι → Vertex K V (World J W S)
  | (j,.inl a) => localCopy S j (v a)
  | (j,.inr b) => piece (rebase (shared S j u) e) b

theorem local_extra (v : α → Vertex K V W) (u : Vertex K U W)
    (e : (ι → V) ≃ₗ[K] (U × S)) (i j : J) (a : α) (b : ι)
    (h : i ≠ j ∨ (v a).zeroPair u) :
    (upper v u e (i,.inl a)).zeroPair (upper v u e (j,.inr b)) := by
  have t := (shared_zero S (v a) u i j h).restrict (contains_self _) (rebase_sub _ e)
  exact t.restrict (contains_self _) (contains_part _ (coordinate K V b))

theorem upper_matches {P : SimpleGraph α} {test : α → Prop}
    (v : α → Vertex K V W) (u : Vertex K U W)
    (e : (ι → V) ≃ₗ[K] (U × S))
    (fit : Matches P v) (hits : ∀ a, test a → (v a).zeroPair u) :
    Matches (amplify P test ι J) (upper v u e) := by
  classical
  rintro ⟨i,a|a⟩ ⟨j,b|b⟩ ne bad
  · apply local_zero
    by_cases ij : i = j
    · subst j
      exact Or.inr (fit a b (fun eq => ne (by rw [eq])) (fun adj => bad ⟨rfl,adj⟩))
    · exact Or.inl ij
  · apply (local_extra v u e i j a b _).1
    by_cases ij : i = j
    · exact Or.inr (hits a (by by_contra h; exact bad ⟨ij,h⟩))
    · exact Or.inl ij
  · apply (local_extra v u e j i b a _).2
    by_cases ij : i = j
    · exact Or.inr (hits b (by by_contra h; exact bad ⟨ij,h⟩))
    · exact Or.inl (Ne.symm ij)
  · have eq : i = j := by by_contra h; exact bad h
    subst j
    exact pieces_off _ (fun ab => ne (by rw [ab]))

end Joint

variable [Fintype α] [Fintype ι] [FiniteDimensional K W] [FiniteDimensional K U]
  {P : SimpleGraph α} {test : α → Prop} {N base cost C k : ℕ}

theorem amplify_upper (v : α → Vertex K (Fin N → K) W) (fit : Matches P v)
    (u : Vertex K U W) (hits : ∀ i, test i → (v i).zeroPair u)
    (dim : finrank K W = base) (rest : finrank K U + cost = Fintype.card ι * N) :
    ∃ M : Blocks (Joint (Fin k) α ι) K N,
      FitsGraph (amplify P test ι (Fin k)) M ∧ M.rank ≤ k * base + cost := by
  classical
  let S := Fin cost → K
  have eq : finrank K (ι → Fin N → K) = finrank K (U × S) := by
    rw [finrank_prod, finrank_pi_fintype]
    simp [S,rest]
  let e := LinearEquiv.ofFinrankEq _ _ eq
  have fitting := Joint.upper_matches (J := Fin k) v u e fit hits
  obtain ⟨M,hM,bound⟩ := upper_from_factors (N := N) _ fitting
    (by rw [finrank_pi,Fintype.card_fin])
  refine ⟨M,hM,?_⟩
  simpa [Joint.World, S, finrank_prod, finrank_pi_fintype, dim] using bound

theorem amplify_profile (charge : Charge P test ι K N base cost C) (hk : C < k)
    (v : α → Vertex K (Fin N → K) W) (fit : Matches P v)
    (u : Vertex K U W) (hits : ∀ i, test i → (v i).zeroPair u)
    (dim : finrank K W = base) (rest : finrank K U + cost = Fintype.card ι * N) :
    IsLeast (rankSet K (amplify P test ι (Fin k)) N) (k * base + cost) := by
  constructor
  · obtain ⟨M,hM,b⟩ := amplify_upper (k := k) v fit u hits dim rest
    exact ⟨M,hM,le_antisymm b (amplify_lower charge hk M hM)⟩
  · rintro _ ⟨M,hM,rfl⟩
    exact amplify_lower charge hk M hM

end
end RankGap.Transfer
