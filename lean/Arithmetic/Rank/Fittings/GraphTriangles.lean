import Arithmetic.Rank.Fittings.Graph922
import Mathlib.Order.Preorder.Finite

/-!
# Triangular and fractional minimal rank of the associated partial matrix

The partial matrix has diagonal ones and known zeroes exactly on nonedges.
At block size N, a known entry is multiplied by the identity of size N,
and all other blocks are free.  For a triangular subpattern, the vertices
whose diagonal entries are retained form an independent set.  Filling just
these diagonal entries proves the triangular upper bound directly.
-/

namespace RankGap.Graph922.Partial

open RankGap Node Module

abbrev Pattern := Node → Node → Prop

def known (i j : Node) : Prop := i = j ∨ Nonedge i j

def triangular (T : Pattern) : Prop :=
  ∀ i j k l, T i j → T k l → T i l ∨ T k j

def admissible (T : Pattern) : Prop := T ≤ known ∧ triangular T

variable {K : Type*} [Field K] {N : ℕ}

def completes (T : Pattern) (M : BlockMatrix K N) : Prop :=
  ∀ i j, T i j → ∀ a b, M (i,a) (j,b) = if i = j ∧ a = b then 1 else 0

def completionRanks (K : Type*) [Field K] (T : Pattern) (N : ℕ) : Set ℕ :=
  {r | ∃ M : BlockMatrix K N, completes T M ∧ M.rank = r}

theorem known_iff (M : BlockMatrix K N) : completes known M ↔ Represents M := by
  constructor
  · intro h
    constructor
    · intro i a b
      simpa using h i i (Or.inl rfl) a b
    · intro i j h' a b
      have ne : i ≠ j := by intro e; subst j; exact nonedge_irrefl i h'
      simpa [ne] using h i j (Or.inr h') a b
  · rintro ⟨d,z⟩ i j (e|h) a b
    · subst j; simp [d]
    · have ne : i ≠ j := by intro e; subst j; exact nonedge_irrefl i h
      simp [ne,z i j h]

theorem known_ranks : completionRanks K known N = rankSet K graph N := by
  ext r
  simp only [completionRanks, rankSet, Set.mem_setOf_eq, known_iff, fits_graph_iff]

noncomputable def mr (K : Type*) [Field K] (T : Pattern) (N : ℕ) :=
  sInf (completionRanks K T N)

noncomputable def tmr (K : Type*) [Field K] :=
  sSup {r : ℕ | ∃ T, Maximal admissible T ∧ mr K T 1 = r}

def normalized (K : Type*) [Field K] : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ x = (mr K known n : ℝ) / n}

noncomputable def fmr (K : Type*) [Field K] := sInf (normalized K)

theorem independent_bound {ι : Type*} [Fintype ι] (f : ι → Node)
    (ind : ∀ i j, i ≠ j → Nonedge (f i) (f j)) : Fintype.card ι ≤ 8 := by
  let M := Cycle.model ℚ (N := 2) (by decide)
  have h := anchor_bound (fun i => (M.vertices (f i)).Q) (fun i => (M.vertices (f i)).L)
    (fun i => (M.vertices (f i)).diag)
    (fun i j h' => (fitting_iff _).mp M.fits _ _ (ind i j h'))
  simp [World, finrank_prod, finrank_pi_fintype, Four] at h
  omega

theorem anchor_independent (i j : Coord) (ij : i ≠ j) : Nonedge (w i) (w j) :=
  Or.inl ((constraint_iff _ _).mpr ⟨.anchors (i,j), decide_eq_true ij, rfl⟩)

def rectangle (i j : Node) := (∃ a, i = w a) ∧ (∃ b, j = w b)

theorem rectangle_ok : admissible rectangle := by
  constructor
  · rintro _ _ ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    by_cases h : a = b
    · exact Or.inl (congrArg w h)
    · exact Or.inr (anchor_independent _ _ h)
  · intro i j k l x y
    exact Or.inl ⟨x.1,y.2⟩

theorem maximal_rectangle : ∃ T, Maximal admissible T ∧ rectangle ≤ T := by
  let S : Set Pattern := {T | admissible T ∧ rectangle ≤ T}
  have ne : S.Nonempty := ⟨rectangle,rectangle_ok,le_rfl⟩
  obtain ⟨T,hT,maximal⟩ := (Set.toFinite S).exists_maximal ne
  exact ⟨T,⟨hT.1,fun U g l => maximal ⟨g,hT.2.trans l⟩ l⟩,hT.2⟩

theorem diagonal_bound {T : Pattern} (good : admissible T) [Fintype {i // T i i}] :
    Fintype.card {i // T i i} ≤ 8 := by
  apply independent_bound (fun i => i.1)
  intro i j ne
  have neq : i.1 ≠ j.1 := fun e => ne (Subtype.ext e)
  rcases good.2 _ _ _ _ i.2 j.2 with h|h
  · exact (good.1 _ _ h).resolve_left neq
  · exact Or.symm ((good.1 _ _ h).resolve_left (Ne.symm neq))

theorem triangular_completion (K : Type*) [Field K] {T : Pattern} (good : admissible T) :
    ∃ M : BlockMatrix K 1, completes T M ∧ M.rank ≤ 8 := by
  classical
  let D := {i // T i i}
  letI : Fintype D := Fintype.ofFinite D
  let P : Matrix (Node × Fin 1) D K :=
    Matrix.of fun i d => if i.1 = d.val then 1 else 0
  let Q : Matrix D (Node × Fin 1) K :=
    Matrix.of fun d j => if d.val = j.1 then 1 else 0
  refine ⟨P*Q, ?_, (Matrix.rank_mul_le_left P Q).trans
    (P.rank_le_card_width.trans (diagonal_bound good))⟩
  intro i j h a b
  rw [Matrix.mul_apply]
  by_cases e : i = j
  · subst j
    let d : D := ⟨i,h⟩
    rw [Fintype.sum_eq_single d]
    · simp [P,Q,d,Subsingleton.elim a b]
    · intro k ne
      have neq : i ≠ k.val := fun eq => ne (Subtype.ext eq.symm)
      simp [P,neq]
  · rw [if_neg (fun p => e p.1)]
    apply Finset.sum_eq_zero
    intro k _
    by_cases same : i = k.val
    · have neq : k.val ≠ j := fun eq => e (same.trans eq)
      simp [Q,neq]
    · simp [P,same]

theorem rectangle_lower {T : Pattern} (le : rectangle ≤ T)
    (M : BlockMatrix K N) (fit : completes T M) : 8 * N ≤ M.rank := by
  have atAnchor (i j : Coord) (a b : Fin N) :
      M (w i,a) (w j,b) = if i = j ∧ a = b then 1 else 0 := by
    simpa using fit _ _ (le _ _ ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩) a b
  have diag (i : Coord) (x : Fin N → K) :
      Lmat M (w i) (Qmat M (w i) x) = x := by
    funext a
    simp [product_entry, atAnchor]
  have off (i j : Coord) (ne : i ≠ j) (x : Fin N → K) :
      Lmat M (w i) (Qmat M (w j) x) = 0 := by
    funext a
    simp [product_entry, atAnchor, ne]
  have bound := anchor_bound (fun i => Qmat M (w i)) (fun i => Lmat M (w i)) diag off
  rw [Matrix.rank_eq_finrank_span_cols]
  simpa [Coord, Four, finrank_pi] using bound

theorem triangular_rank (K : Type*) [Field K] : tmr K = 8 := by
  let S := {r : ℕ | ∃ T, Maximal admissible T ∧ mr K T 1 = r}
  have ub : ∀ r ∈ S, r ≤ 8 := by
    rintro _ ⟨T,g,rfl⟩
    obtain ⟨M,fit,small⟩ := triangular_completion K g.1
    exact (Nat.sInf_le (s := completionRanks K T 1) ⟨M,fit,rfl⟩).trans small
  have eight : 8 ∈ S := by
    obtain ⟨T,g,le⟩ := maximal_rectangle
    obtain ⟨M,fit,small⟩ := triangular_completion K g.1
    have ne : (completionRanks K T 1).Nonempty := ⟨_,M,fit,rfl⟩
    refine ⟨T,g,le_antisymm (ub _ ⟨T,g,rfl⟩) ?_⟩
    obtain ⟨A,hA,eq⟩ := Nat.sInf_mem ne
    unfold mr
    rw [← eq]
    exact rectangle_lower le A hA
  exact IsGreatest.csSup_eq ⟨eight,fun _ h => ub _ h⟩

theorem minimal_rank (K : Type*) [Field K] (hn : 0 < N) :
    mr K known N = 8*N+1 := by
  unfold mr
  rw [known_ranks]
  exact (profile K hn).csInf_eq

theorem normalized_subset (K : Type*) [Field K] : normalized K ⊆ ratios K graph := by
  rintro x ⟨n,hn,rfl⟩
  rw [minimal_rank K hn]
  exact ⟨n,hn,_,(profile K hn).1,rfl⟩

theorem fractional_rank (K : Type*) [Field K] : fmr K = 8 := by
  have bound : IsGLB (normalized K) 8 := by
    refine ⟨fun x h => (gap K (normalized_subset K h)).le, ?_⟩
    intro x lb
    apply (greatest_lower_bound K).2
    rintro _ ⟨n,hn,r,hr,rfl⟩
    have le : mr K known n ≤ r := by
      rw [minimal_rank K hn]
      exact (profile K hn).2 hr
    exact (lb (show (mr K known n : ℝ) / n ∈ normalized K from ⟨n,hn,rfl⟩)).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (Nat.cast_nonneg _))
  exact bound.csInf_eq ⟨_,1,by decide,rfl⟩

/-- Grossmann and Woerdeman §5.2(3) and the attainment part of §5.2(4). -/
theorem counterexample (K : Type*) [Field K] :
    tmr K = 8 ∧ fmr K = 8 ∧ mr K known 1 = 9 ∧ fmr K ∉ normalized K := by
  refine ⟨triangular_rank K, fractional_rank K, minimal_rank K (by decide), ?_⟩
  rw [fractional_rank, ← value K]
  exact fun h => unattained K (normalized_subset K h)

theorem trichotomy_fails (K : Type*) [Field K] :
    ¬ (((tmr K : ℝ) < fmr K ∧ fmr K < mr K known 1) ∨
        ((tmr K : ℝ) = fmr K ∧ fmr K = mr K known 1)) := by
  obtain ⟨t,f,m,_⟩ := counterexample K
  rw [t,f,m]
  norm_num

end RankGap.Graph922.Partial
