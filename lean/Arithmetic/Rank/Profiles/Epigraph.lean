import Arithmetic.Rank.Profiles.Period
import Mathlib.GroupTheory.Finiteness

/-!
The epigraph of a subadditive integral cost is an additive monoid.
Attainment is equivalent to finite generation. Without attainment,
new record slopes give indecomposable elements arbitrarily far out.
-/

namespace Profile

variable {a : ℕ → ℕ} {k n : ℕ}

def epigraph (ha : Subadd a) : AddSubmonoid (ℕ × ℕ) where
  carrier := {x | a x.1 ≤ x.2}
  zero_mem' := ha.1.le
  add_mem' {x y} hx hy := (ha.2 x.1 y.1).trans (Nat.add_le_add hx hy)

@[simp] theorem mem_epigraph (ha : Subadd a) (x : ℕ × ℕ) :
    x ∈ epigraph ha ↔ a x.1 ≤ x.2 := Iff.rfl

private def supporting (a : ℕ → ℕ) (k : ℕ) : AddSubmonoid (ℕ × ℕ) where
  carrier := {x | a k * x.1 ≤ x.2 * k}
  zero_mem' := by change a k * 0 ≤ 0*k; simp
  add_mem' {x y} hx hy := by
    change a k * (x.1 + y.1) ≤ (x.2+y.2)*k
    rw [Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add hx hy

/-- A least slope on a bounded interval. All comparisons are integral. -/
theorem prefix_best (a : ℕ → ℕ) (L : ℕ) :
    ∃ k, 0 < k ∧ k ≤ L+1 ∧ ∀ i ≤ L+1, a k*i ≤ a i*k := by
  induction L with
  | zero =>
    refine ⟨1,by decide,le_rfl,fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with h|h
    · simp [h]
    · rw [show i = 1 by omega]
  | succ L ih =>
    obtain ⟨k,hk,hk',best⟩ := ih
    let m := L+1+1
    by_cases h : a k*m ≤ a m*k
    · refine ⟨k,hk,by omega,fun i hi => ?_⟩
      rcases hi.eq_or_lt with he|hl
      · exact he.symm ▸ h
      · exact best _ (by omega)
    · refine ⟨m,Nat.succ_pos _,le_rfl,fun i hi => ?_⟩
      rcases hi.eq_or_lt with he|hl
      · rw [he]
      apply Nat.le_of_mul_le_mul_right _ hk
      calc
        a m*i*k = a m*k*i := by ring
        _ ≤ a k*m*i := Nat.mul_le_mul_right _ (le_of_not_ge h)
        _ = a k*i*m := by ring
        _ ≤ a i*k*m := Nat.mul_le_mul_right _ (best i (by omega))
        _ = a i*m*k := by ring

theorem optimal_of_fg (ha : Subadd a) (h : (epigraph ha).FG) : ∃ k, Optimal a k := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨k,hk,_,best⟩ := prefix_best a (S.sup Prod.fst)
  have hs : (S : Set (ℕ × ℕ)) ⊆ (epigraph ha : Set _) :=
    AddSubmonoid.closure_le.mp hS.le
  have hle : epigraph ha ≤ supporting a k := by
    rw [← hS,AddSubmonoid.closure_le]
    intro x hx
    have bound : x.1 ≤ S.sup Prod.fst := Finset.le_sup (show x ∈ S from hx)
    exact (best x.1 (Nat.le_succ_of_le bound)).trans (Nat.mul_le_mul_right k (hs hx))
  exact ⟨k,hk,fun n => hle (show (n,a n) ∈ epigraph ha from (mem_epigraph _ _).mpr (Nat.le_refl _))⟩

theorem Optimal.epigraph_fg (hk : Optimal a k) (ha : Subadd a) :
    (epigraph ha).FG := by
  obtain ⟨L,hL,tiles⟩ := hk.finite_residuals ha
  let S := insert (0,1) ((Finset.range (L+1)).image (fun i => (i,a i)))
  let P := AddSubmonoid.closure (↑S : Set (ℕ × ℕ))
  refine ⟨S,le_antisymm (AddSubmonoid.closure_le.mpr ?_) ?_⟩
  · intro x hx
    have h : x = (0,1) ∨ ∃ i < L+1, (i,a i) = x := by
      simpa [S] using hx
    rcases h with rfl|⟨i,_,rfl⟩
    · simp [ha.1]
    · simp
  · have v : (0,1) ∈ P := AddSubmonoid.subset_closure (by simp [S])
    have piece (i : ℕ) (hi : i ≤ L) : (i,a i) ∈ P := by
      apply AddSubmonoid.subset_closure
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
    rintro ⟨n,c⟩ (hc : a n ≤ c)
    obtain ⟨i,hi,q,hn,he⟩ := tiles n
    have h := P.add_mem (P.add_mem (piece i hi) (P.nsmul_mem (piece k hL) q))
      (P.nsmul_mem v (c-a n))
    have eq : (i,a i) + q • (k,a k) + (c-a n) • (0,1) = (n,c) := by
      apply Prod.ext
      · simp [Nat.mul_comm,hn]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
        rw [Nat.mul_comm q (a k), ← he, Nat.add_sub_of_le hc]
    rwa [eq] at h

theorem epigraph_fg_iff (ha : Subadd a) : (epigraph ha).FG ↔ ∃ k, Optimal a k :=
  ⟨optimal_of_fg ha, fun ⟨_,hk⟩ => hk.epigraph_fg ha⟩

/-- A strict record is tested only against earlier positive sizes. -/
def RecordAt (a : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ i, 0 < i → i < n → a n*i < a i*n

theorem records_unbounded (ha : ¬∃ k, Optimal a k) (N : ℕ) :
    ∃ n > N, RecordAt a n := by
  obtain ⟨k,hk,_,best⟩ := prefix_best a N
  have h : ∃ m, a m*k < a k*m := by
    by_contra h
    exact ha ⟨k,hk,fun m => le_of_not_gt (fun hm => h ⟨m,hm⟩)⟩
  let n := Nat.find h
  have hn : a n*k < a k*n := Nat.find_spec h
  have large : N < n := by
    by_contra! hle
    exact hn.not_ge (best n (Nat.le_succ_of_le hle))
  refine ⟨n,large,Nat.zero_lt_of_lt large,fun i hi hin => ?_⟩
  have hb : a k*i ≤ a i*k := le_of_not_gt (Nat.find_min h hin)
  apply Nat.lt_of_mul_lt_mul_right (a := k)
  calc
    a n*i*k = a n*k*i := by ring
    _ < a k*n*i := Nat.mul_lt_mul_of_pos_right hn hi
    _ = a k*i*n := by ring
    _ ≤ a i*k*n := Nat.mul_le_mul_right _ hb
    _ = a i*n*k := by ring

theorem RecordAt.strict (hn : RecordAt a n) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (h : n = i+j) :
    a n < a i + a j := by
  apply Nat.lt_of_mul_lt_mul_right (a := n)
  have h₁ := hn.2 i hi (by omega)
  have h₂ := hn.2 j hj (by omega)
  rw [Nat.add_mul]
  calc
    a n * n = a n * i + a n * j := by rw [← Nat.mul_add, ← h]
    _ < _ := Nat.add_lt_add h₁ h₂

theorem RecordAt.indecomposable (ha : Subadd a) (hn : RecordAt a n)
    {x y : ℕ × ℕ} (hx : x ∈ epigraph ha) (hy : y ∈ epigraph ha)
    (h : x+y = (n,a n)) : x = 0 ∨ y = 0 := by
  obtain ⟨i,c⟩ := x
  obtain ⟨j,d⟩ := y
  have h₁ : i+j = n := congrArg Prod.fst h
  have h₂ : c+d = a n := congrArg Prod.snd h
  change a i ≤ c at hx
  change a j ≤ d at hy
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · have hj : j = n := by omega
    subst j
    exact Or.inl (Prod.ext rfl (show c = 0 by omega))
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · have hi : i = n := by omega
    subst i
    exact Or.inr (Prod.ext rfl (show d = 0 by omega))
  exact False.elim ((hn.strict hi hj h₁.symm).not_ge (h₂ ▸ Nat.add_le_add hx hy))

end Profile
