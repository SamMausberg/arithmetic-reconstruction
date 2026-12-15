import Arithmetic.Foundations.Coordinates.Flow20

/-!
# Two dimension estimates for minimally dependent lower lines

The first part refines the edge selection bound of Flow20 to the exact
integer estimate for both parities in Paper SX, Theorem 2.1.

The second part treats the last step of Theorem 4.1. The maps into each
endpoint and the coefficient projections onto its edges can mix all
copies. The hypothesis on the terms is that each term contributes at
most at its own edge. No direct-sum hypothesis on the terms is needed.
-/
namespace Simplex20
open Module Submodule Flow20

/-- In dimension n the bound depends on the parity of n+1, the number
of labels. We use a doubled inequality to avoid rounding. -/
def bound (n c : ℕ) : Prop :=
  if n % 2 = 0 then 2*c + n ≤ n*n + 2 else 2*c ≤ n*n + 1

theorem parity_bound {n u c : ℕ} (hn : 1 ≤ n)
    (hr : c + n ≤ (n + 1) * u) (hs : c + n * u ≤ n * n + u) :
    bound n c := by
  unfold bound
  split
  next he =>
    by_cases h : 2 * u ≤ n
    · nlinarith [Nat.mul_le_mul_left (n + 1) h]
    · have h₂ : n + 2 ≤ 2 * u := by omega
      have h₃ := Nat.mul_le_mul_left (n - 1) h₂
      rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul] at h₃
      have a := Nat.mul_le_mul_right (n+2) hn
      have b := Nat.mul_le_mul_right (2*u) hn
      rw [Nat.one_mul] at a b
      nlinarith [Nat.sub_add_cancel a, Nat.sub_add_cancel b]
  next => exact scalar_bound hn hr hs

theorem odd_labels {d c : ℕ} (h : bound (2*d) c) :
    c + d ≤ 2*d*d + 1 := by
  rw [bound, if_pos (by omega)] at h
  nlinarith

theorem even_labels {d c : ℕ} (hd : 1 ≤ d) (h : bound (2*d-1) c) :
    c + 2*d ≤ 2*d*d + 1 := by
  rw [bound, if_neg (by omega)] at h
  have hs : 2*d-1+1 = 2*d := by omega
  nlinarith [congrArg (fun a : ℕ => a*a) hs]

variable {K E V ι : Type*} [Field K]
  [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V]

/-- A single set of edges of the indicated size suffices for every
boundary tuple. H is the upper space at the centre of the star A.
The map σ is addition on the direct sum in the application. -/
theorem simplex_bound_exact [FiniteDimensional K E] [FiniteDimensional K V]
    (W : ι → Submodule K E) (A : Finset ι)
    (σ : E →ₗ[K] V) (leaf : ι → E →ₗ[K] V)
    (H : Submodule K V) (U : ι → Submodule K V)
    (hn : 1 ≤ finrank K V) (hsize : A.card = finrank K V)
    (hdim : finrank K E ≤ finrank K H + ∑ i ∈ A, finrank K (U i))
    (hmax : ∀ i ∈ A, finrank K (U i) ≤ finrank K H)
    (hsurj : Function.Surjective σ) (hzero : ∀ i, W i ≤ LinearMap.ker σ)
    (hinj : ∀ i ∈ A, Disjoint (W i) (LinearMap.ker (leaf i)))
    (hoff : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → W j ≤ LinearMap.ker (leaf i))
    (honto : ∀ i ∈ A, H ⊓ U i ≤ (W i).map (leaf i)) :
    ∃ B : Finset ι, bound (finrank K V) B.card ∧
      ∀ x ∈ (⨆ i, W i), ∃ f : ∀ i, W i, ∑ i ∈ B, (f i : E) = x := by
  obtain ⟨B, _, hB, hb⟩ := complete_edges W ∅
  obtain ⟨C, _, hC, hc⟩ := complete_edges W A
  have small : ∃ D : Finset ι, part W D = ⨆ i, W i ∧
      D.card ≤ B.card ∧ D.card ≤ C.card := by
    rcases le_total B.card C.card with h | h
    · exact ⟨B, hB, le_rfl, h⟩
    · exact ⟨C, hC, h, le_rfl⟩
  obtain ⟨D, eq, hDB, hDC⟩ := small
  refine ⟨D, ?_, fun x hx => decompose eq x hx⟩
  have r := full_rank W σ hsurj hzero
  have q := star_bound W A leaf H U hinj hoff honto
  have m := Finset.sum_le_sum hmax
  rw [Finset.sum_const, smul_eq_mul] at m
  rw [hsize] at m hc q
  rw [Finset.card_empty] at hb
  apply parity_bound (u := finrank K H) hn
  · rw [Nat.succ_mul]
    omega
  · omega

/-- Every occurrence of the identity on V as a projection of a
decomposition requires at least dim V terms surviving that projection. -/
theorem projection_cost {J : Type*} (s : Finset J) (b : J → E)
    (φ : J → E →ₗ[K] K) (u : V →ₗ[K] E) (π : E →ₗ[K] V)
    (hid : ∀ y, ∑ j ∈ s, φ j y • b j = y)
    (hsplit : ∀ x, π (u x) = x)
    (r : Finset J) (hr : r ⊆ s)
    (hoff : ∀ j ∈ s, j ∉ r → ∀ x, φ j (u x) • π (b j) = 0) :
    finrank K V ≤ r.card := by
  classical
  let v : r → V := fun j => π (b j)
  have hspan : span K (Set.range v) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have eq : ∑ j ∈ r, φ j (u x) • π (b j) = x := by
      rw [Finset.sum_subset hr (fun j hj hn => hoff j hj hn x)]
      simpa only [map_sum, map_smul, hsplit] using congrArg π (hid (u x))
    rw [← eq]
    exact Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  have hle : finrank K (span K (Set.range v)) ≤ Fintype.card r :=
    finrank_range_le_card v
  rw [hspan] at hle
  simpa only [finrank_top, Fintype.card_coe] using hle

/-- If the projected tests are supported on disjoint classes of terms
then the lower bounds add. In SX the ι are edges and V is the copy
space of dimension N. -/
theorem disjoint_edge_cost {J : Type*} [Fintype ι] (s : Finset J)
    (b : J → E) (φ : J → E →ₗ[K] K)
    (u : ι → V →ₗ[K] E) (π : ι → E →ₗ[K] V) (edge : J → ι)
    (hid : ∀ y, ∑ j ∈ s, φ j y • b j = y)
    (hsplit : ∀ i x, π i (u i x) = x)
    (hoff : ∀ i, ∀ j ∈ s, edge j ≠ i → ∀ x, φ j (u i x) • π i (b j) = 0) :
    Fintype.card ι * finrank K V ≤ s.card := by
  classical
  have cost : ∀ i, finrank K V ≤ (s.filter fun j => edge j = i).card := by
    intro i
    apply projection_cost s b φ (u i) (π i) hid (hsplit i) _ (Finset.filter_subset _ _)
    intro j hj hn
    exact hoff i j hj (fun eq => hn (Finset.mem_filter.mpr ⟨hj, eq⟩))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cost i)
  have hcard : Set.MapsTo edge (s : Set J) ((Finset.univ : Finset ι) : Set ι) :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.card_eq_sum_card_fiberwise hcard] at hsum
  simpa only [Finset.sum_const, smul_eq_mul, Finset.card_univ] using hsum


variable {A : Type*} [Fintype A]

/-- If a rank-one term contributes to the coefficient at the left
endpoint, the relation on all vertices forces a second active vertex.
The coefficient test singles out the right endpoint. -/
theorem contributing_edge (p : A → V →ₗ[K] E) (U : A → Submodule K E)
    (a b : A) (π : E →ₗ[K] V) (v : E) (φ : E →ₗ[K] K)
    (hrel : ∀ x, ∑ t, p t x = 0)
    (hallowed : ∀ t x, φ (p t x) ≠ 0 → v ∈ U t)
    (hkill : ∀ t, t ≠ a → t ≠ b → U a ⊓ U t ≤ LinearMap.ker π)
    (hx : ∃ x, φ (p a x) • π v ≠ 0) :
    v ∈ U a ⊓ U b := by
  obtain ⟨x, hx⟩ := hx
  have hp : φ (p a x) ≠ 0 := fun he => hx (by rw [he, zero_smul])
  have hv : π v ≠ 0 := fun he => hx (by rw [he, smul_zero])
  have ha := hallowed a x hp
  refine Submodule.mem_inf.mpr ⟨ha, ?_⟩
  have exists_other : ∃ t, t ≠ a ∧ φ (p t x) ≠ 0 := by
    by_contra! h
    have hz := congrArg φ (hrel x)
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
      (fun t _ hne => h t hne)] at hz
    exact hp hz
  obtain ⟨t, hne, ht⟩ := exists_other
  have hu := hallowed t x ht
  by_cases heq : t = b
  · exact heq ▸ hu
  · exact False.elim (hv (LinearMap.mem_ker.mp (hkill t hne heq
      (Submodule.mem_inf.mpr ⟨ha, hu⟩))))

/-- The dimension bound on the number of rank-one terms in SX, §4.
Here A indexes the vertices, ι the oriented edges (one orientation
each), V the space of copies, E the joint ambient space. At each
edge the map π extracts its coefficient from the left endpoint, so
it is a left inverse there and vanishes on every other intersection.
The geometric hypotheses are independent of the decomposition. -/
theorem graph_lower [Fintype ι] [Nonempty ι] {J : Type*}
    (p : A → V →ₗ[K] E) (U : A → Submodule K E)
    (l r : ι → A) (π : ι → E →ₗ[K] V)
    (hrel : ∀ x, ∑ t, p t x = 0)
    (hsplit : ∀ i x, π i (p (l i) x) = x)
    (hkill : ∀ i t, t ≠ l i → t ≠ r i →
        U (l i) ⊓ U t ≤ LinearMap.ker (π i))
    (hsep : ∀ i j, i ≠ j →
        Disjoint (U (l i) ⊓ U (r i)) (U (l j) ⊓ U (r j)))
    (s : Finset J) (b : J → E) (φ : J → E →ₗ[K] K)
    (hid : ∀ y, ∑ j ∈ s, φ j y • b j = y)
    (hallowed : ∀ j ∈ s, ∀ t x, φ j (p t x) ≠ 0 → b j ∈ U t) :
    Fintype.card ι * finrank K V ≤ s.card := by
  classical
  have assign : ∀ j, ∃ e, ∀ i, j ∈ s → e ≠ i → ∀ x, φ j (p (l i) x) • π i (b j) = 0 := by
    intro j
    by_cases active : ∃ i x, φ j (p (l i) x) • π i (b j) ≠ 0
    · obtain ⟨e, z, hz⟩ := active
      refine ⟨e, ?_⟩
      intro i hj hi x
      by_contra hx
      have he := contributing_edge p U (l e) (r e) (π e) (b j) (φ j)
        hrel (hallowed j hj) (hkill e) ⟨z, hz⟩
      have hf := contributing_edge p U (l i) (r i) (π i) (b j) (φ j)
        hrel (hallowed j hj) (hkill i) ⟨x, hx⟩
      have hzero := Submodule.disjoint_def.mp (hsep e i hi) (b j) he hf
      exact hx (by rw [hzero, map_zero, smul_zero])
    · exact ⟨Classical.arbitrary ι, fun i _ _ x =>
        by_contradiction fun h => active ⟨i, x, h⟩⟩
  obtain ⟨edge, hedges⟩ := Classical.axiomOfChoice assign
  exact disjoint_edge_cost s b φ (fun e => p (l e)) π edge hid hsplit
    (fun i j hj => hedges j i hj)

end Simplex20
