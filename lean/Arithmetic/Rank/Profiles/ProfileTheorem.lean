import Arithmetic.Rank.Profiles.ProfileCosts

/-!
# A universal finite polynomial for an attained cost profile
-/
namespace Profile
open NCPoly Finset
noncomputable section
universe u

variable {ι : Type}

theorem choose_rank (K : Type*) [Field K] {N r : ℕ} (hr : r ≤ N) :
    ∃ A : Matrix (Fin N) (Fin N) K, A.rank = r := by
  classical
  let w : Fin N → K := fun i ↦ if i.val < r then 1 else 0
  refine ⟨Matrix.diagonal w, ?_⟩
  rw [Matrix.rank_diagonal]
  have hp : ∀ i : Fin N, w i ≠ 0 ↔ i.val < r := by
    intro i
    simp [w]
  let e : {i // w i ≠ 0} ≃ Fin r :=
    { toFun := fun i ↦ ⟨i.val.val, (hp _).mp i.property⟩
      invFun := fun j ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hr⟩, (hp _).mpr j.isLt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin r)

/-- The profile of a single matrix with finitely many noncommuting
variables, fixed before the field and block size are specified. -/
def PolynomialProfile (a : ℕ → ℕ) : Prop :=
  ∃ (α m n : Type) (_ : Fintype α) (_ : Fintype m) (_ : Fintype n)
    (P : Matrix m n (Expr α)),
    ∀ (K : Type u) [Field K] (N : ℕ), 0 < N →
      IsLeast {v | ∃ X : α → Matrix (Fin N) (Fin N) K, v = rank P X} (a N)

theorem Program.minimum [Fintype ι] {c : Cost ι} (hc : Program.{u} c) (a : ℕ → ℕ)
    (h : ∀ N, 0 < N → IsLeast {v | ∃ x : ι → ℕ, (∀ i, x i ≤ N) ∧ v = c N x} (a N)) :
    PolynomialProfile.{u} a := by
  obtain ⟨α, m, n, _, _, _, P, hP⟩ := hc
  refine ⟨ι ⊕ α, m, n, inferInstance, inferInstance, inferInstance, P, ?_⟩
  intro K _ N hn
  constructor
  · obtain ⟨x, hx, he⟩ := (h N hn).1
    choose X hX using fun i ↦ choose_rank K (hx i)
    obtain ⟨Y, hY⟩ := (hP K N X).1
    refine ⟨Sum.elim X Y, he.trans ?_⟩
    rw [← hY, show (fun i ↦ (X i).rank) = x from funext hX]
  · rintro _ ⟨Z, rfl⟩
    let X := Z ∘ Sum.inl
    let Y := Z ∘ Sum.inr
    have hx : ∀ i, (X i).rank ≤ N := fun i ↦
      (X i).rank_le_card_width.trans_eq (Fintype.card_fin N)
    have he : Sum.elim X Y = Z := by funext i; cases i <;> rfl
    exact ((h N hn).2 ⟨_, hx, rfl⟩).trans ((hP K N X).2 ⟨Y, by rw [he]⟩)

theorem Menu.program [Fintype ι] (M : Menu ι) : Program.{u} M.value := by
  have hs : Direct.{u} (fun _ x ↦ ∑ i, M.size i * x i) :=
    direct_sum univ _ (fun i ↦ (direct_var i).mul (M.size i))
  have hc : Direct.{u} (fun _ x ↦ ∑ i, M.cost i * x i) :=
    direct_sum univ _ (fun i ↦ (direct_var i).mul (M.cost i))
  have h₁ := (direct_size ι).sub hs
  have h₂ := hs.sub (direct_size ι)
  exact hc.program.add ((h₁.add h₂).mul M.penalty)

/-- Every subadditive nonnegative integer profile attaining its lowest
ratio is the exact minimum-rank profile of one finite polynomial matrix. -/
theorem subadditive_profile {a : ℕ → ℕ} (ha : Subadd a) (h : ∃ k, Optimal a k) :
    PolynomialProfile.{u} a := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨L, M, hM⟩ := hk.finite_menu ha
  exact M.program.minimum _ hM

/-- Arbitrary additive submonoids cost at most one extra rank per size. -/
def indicator (S : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact if n ∈ S then 0 else 1

theorem indicator_zero {S : Set ℕ} {n : ℕ} : indicator S n = 0 ↔ n ∈ S := by
  classical
  simp [indicator]

theorem indicator_subadd (S : Set ℕ) (h0 : 0 ∈ S)
    (hadd : ∀ m ∈ S, ∀ n ∈ S, m+n ∈ S) : Subadd (indicator S) := by
  classical
  refine ⟨indicator_zero.mpr h0, ?_⟩
  intro m n
  by_cases hm : m ∈ S
  · by_cases hn : n ∈ S
    · rw [indicator_zero.mpr (hadd _ hm _ hn)]
      exact Nat.zero_le _
    · simp only [indicator, if_pos hm, if_neg hn]
      split <;> omega
  · simp only [indicator, if_neg hm]
    split <;> split <;> omega

theorem indicator_profile (S : Set ℕ) (h0 : 0 ∈ S)
    (hadd : ∀ m ∈ S, ∀ n ∈ S, m+n ∈ S) (hne : ∃ k ∈ S, 0 < k) :
    PolynomialProfile.{u} (indicator S) := by
  obtain ⟨k, hk, hk'⟩ := hne
  apply subadditive_profile (indicator_subadd S h0 hadd)
  exact ⟨k, hk', fun n ↦ by rw [indicator_zero.mpr hk, zero_mul]; exact Nat.zero_le _⟩

end
end Profile
