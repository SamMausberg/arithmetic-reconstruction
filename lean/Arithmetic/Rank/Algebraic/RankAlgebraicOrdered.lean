import Arithmetic.Rank.Algebraic.RankAlgebraicJoint

/-!
Ordered-tuple formulation. The coordinates labeled at most i give the
i-th output projection, ensuring nesting for all outputs at once.
-/
namespace RankAlgebraic
open NCPoly
noncomputable section

variable {b : ℕ} (a : Fin b → ℝ)

def boundary : ℕ → ℝ
  | 0 => 0
  | k+1 => if h : k < b then a ⟨k,h⟩ else 1

def gap (j : Fin (b+1)) := boundary a (j.val+1) - boundary a j.val

def initial (i : Fin b) := Finset.univ.filter (fun j : Fin (b+1) => j.val < i.val+1)

theorem gap_algebraic (ha : ∀ i, IsAlgebraic ℤ (a i)) :
    ∀ j, IsAlgebraic ℤ (gap a j) := by
  have h (k : ℕ) : IsAlgebraic ℤ (boundary a k) := by
    cases k with
    | zero => exact isAlgebraic_zero
    | succ k =>
      rw [boundary]
      split
      · exact ha _
      · exact isAlgebraic_one
  exact fun j => (h _).sub (h _)

theorem gap_pos (hm : StrictMono a) (hp : ∀ i, 0 < a i) (hl : ∀ i, a i < 1) :
    ∀ j, 0 < gap a j := by
  rintro ⟨j,hj⟩
  apply sub_pos.mpr
  change boundary a j < boundary a (j+1)
  cases j with
  | zero =>
    rw [boundary,boundary]
    split
    · exact hp _
    · exact zero_lt_one
  | succ j =>
    rw [boundary,boundary,dif_pos (show j < b by omega)]
    split
    · exact hm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    · exact hl _

theorem gap_sum : ∑ j, gap a j = 1 := by
  rw [show gap a = fun j => boundary a (j.val+1) - boundary a j.val from rfl,
    Fin.sum_univ_eq_sum_range (fun j => boundary a (j+1)-boundary a j),
    Finset.sum_range_sub]
  simp [boundary]

theorem initial_sum (i : Fin b) : ∑ j ∈ initial i, gap a j = a i := by
  have he : (Finset.range (b+1)).filter (fun j => j < i.val+1) = Finset.range (i.val+1) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [initial,Finset.sum_filter]
  change ∑ j : Fin (b+1), (if j.val < i.val+1 then boundary a (j.val+1)-boundary a j.val
    else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < i.val+1 then
    boundary a (j+1)-boundary a j else 0),← Finset.sum_filter,he,Finset.sum_range_sub]
  simp [boundary,i.isLt]

theorem ordered (ha : ∀ i, IsAlgebraic ℤ (a i)) (hm : StrictMono a)
    (hp : ∀ i, 0 < a i) (hl : ∀ i, a i < 1) :
    ∃ (I T : Type) (_ : Fintype I) (_ : Fintype T)
      (f : T → Expr I) (c : ℕ) (p : Fin b → Expr I),
      ∀ (K : Type*) [Field K],
        (∀ i, Stable K f c (p i) (a i)) ∧
        (∀ k : ℕ, ∃ n > k, ∃ X : I → Matrix (Fin n) (Fin n) K,
          defect f X ≤ Fintype.card T ∧ (∀ r, PartialMatrix (X r)) ∧
          ∃ θ : Fin n → Fin (b+1), ∀ i, Projects (eval X (p i)) θ (initial i)) ∧
        (∀ i, IsGLB (NCPoly.costs K (charge f c (p i))) (a i)) := by
  obtain ⟨I,T,hI,hT,f,c,p,h⟩ := simultaneous (gap a) (gap_algebraic a ha)
    (gap_pos a hm hp hl) (gap_sum a)
  refine ⟨I,T,hI,hT,f,c,fun i => p (initial i),fun K _ =>
    ⟨fun i => ?_,fun k => ?_,fun i => ?_⟩⟩
  · intro n X
    simpa only [initial_sum] using (h K).1 (initial i) X
  · obtain ⟨n,hn,X,hX,hp,θ,hθ⟩ := (h K).2.1 k
    exact ⟨n,hn,X,hX,hp,θ,fun i => hθ (initial i)⟩
  · simpa only [initial_sum] using (h K).2.2 (initial i)

end
end RankAlgebraic
