import Arithmetic.Rank.Profiles.ProfileTheorem

/-!
# Packing partial columns by an integer cost, at every multiplicity

A pattern is any allowed subset of the labels. The one size restriction
is nonemptiness. No matroid structure is used in the reduction.
-/
namespace Profile

open Finset
noncomputable section
universe u

structure Family (α β : Type) where
  patterns : β → Finset α
  width : ℕ
  nonempty : ∀ i, (patterns i).Nonempty

namespace Family

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
variable (F : Family α β)

def used (x : β → ℕ) (e : α) : ℕ :=
  ∑ i, if e ∈ F.patterns i then x i else 0

def Fits (N : ℕ) (x : β → ℕ) : Prop :=
  (∑ i, x i) ≤ F.width * N ∧ ∀ e, F.used x e ≤ N

def holes (N : ℕ) (x : β → ℕ) : ℕ := ∑ e, (N - F.used x e)

def excess (N : ℕ) (x : β → ℕ) : ℕ :=
  ((∑ i, x i) - F.width * N) + ∑ e, (F.used x e - N)

def price (N : ℕ) (x : β → ℕ) : ℕ :=
  F.holes N x + Fintype.card α * F.excess N x

omit [Fintype α] in
theorem fits_zero (N : ℕ) : F.Fits N 0 := by simp [Fits, used]

omit [Fintype α] in
theorem size_le {N : ℕ} {x : β → ℕ} (h : F.Fits N x) (i : β) : x i ≤ N := by
  obtain ⟨e, he⟩ := F.nonempty i
  apply le_trans _ (h.2 e)
  unfold used
  simpa [he] using single_le_sum (f := fun j ↦ if e ∈ F.patterns j then x j else 0)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

theorem price_of_fits {N : ℕ} {x : β → ℕ} (h : F.Fits N x) :
    F.price N x = F.holes N x := by
  simp [price, excess, Nat.sub_eq_zero_of_le h.1, fun e ↦ Nat.sub_eq_zero_of_le (h.2 e)]

omit [Fintype α] in
theorem violation {N : ℕ} {x : β → ℕ} (h : ¬ F.Fits N x) :
    ∃ i, 0 < x i ∧ (F.width * N < ∑ j, x j ∨
      ∃ e ∈ F.patterns i, N < F.used x e) := by
  by_cases ht : F.width * N < ∑ j, x j
  · obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt
      (Nat.zero_le _) ht))
    exact ⟨i, Nat.pos_of_ne_zero hi, .inl ht⟩
  have hex : ¬ ∀ e, F.used x e ≤ N := fun hall ↦ h ⟨le_of_not_gt ht, hall⟩
  obtain ⟨e, he⟩ := not_forall.mp hex
  have hn := Nat.lt_of_not_ge he
  have hm : F.used x e ≠ 0 := by omega
  unfold used at hm
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hm
  by_cases hi' : e ∈ F.patterns i
  · exact ⟨i, Nat.pos_of_ne_zero (by simpa [hi'] using hi), .inr ⟨e, hi', hn⟩⟩
  · simp [hi'] at hi

theorem remove_one {N : ℕ} {x : β → ℕ} (h : ¬ F.Fits N x) :
    ∃ y, (∑ j, y j) < ∑ j, x j ∧ F.price N y ≤ F.price N x := by
  classical
  obtain ⟨i, hi, hbad⟩ := F.violation h
  let y := Function.update x i (x i - 1)
  have hsplit : ∀ j, x j = y j + if j = i then 1 else 0 := by
    intro j
    by_cases hj : j = i
    · subst j; simp [y, Nat.sub_add_cancel hi]
    · simp [y, hj]
  have ht : (∑ j, x j) = (∑ j, y j) + 1 := by
    conv_lhs => arg 2; ext j; rw [hsplit j]
    rw [sum_add_distrib]
    simp
  have hu : ∀ e, F.used x e = F.used y e + if e ∈ F.patterns i then 1 else 0 := by
    intro e
    have hh : ∀ j, (if e ∈ F.patterns j then x j else 0) =
        (if e ∈ F.patterns j then y j else 0) +
        if j = i then (if e ∈ F.patterns i then 1 else 0) else 0 := by
      intro j
      rw [hsplit j]
      by_cases hj : j = i
      · subst j; split <;> simp [*]
      · simp [hj]
    simp only [used, hh, sum_add_distrib]
    simp
  have hh : F.holes N y ≤ F.holes N x + Fintype.card α := by
    have hc : (∑ e : α, (1 : ℕ)) = Fintype.card α := by simp
    unfold holes
    rw [← hc, ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    rw [hu]
    split <;> omega
  have hs : (∑ e, (F.used y e - N)) ≤ ∑ e, (F.used x e - N) := by
    apply sum_le_sum
    intro e _
    rw [hu]
    omega
  have he : F.excess N y + 1 ≤ F.excess N x := by
    unfold excess
    rcases hbad with hbad | ⟨e, hmem, he⟩
    · omega
    have hs' : (∑ e, (F.used y e - N)) < ∑ e, (F.used x e - N) := by
      apply sum_lt_sum
      · intro t _
        rw [hu]
        omega
      · refine ⟨e, mem_univ _, ?_⟩
        rw [hu e, if_pos hmem] at he ⊢
        omega
    omega
  refine ⟨y, by omega, ?_⟩
  have hm := Nat.mul_le_mul_left (Fintype.card α) he
  rw [Nat.mul_succ] at hm
  unfold price
  omega

theorem clip (N : ℕ) (x : β → ℕ) :
    ∃ y, F.Fits N y ∧ F.holes N y ≤ F.price N x := by
  by_cases h : F.Fits N x
  · exact ⟨x, h, (F.price_of_fits h).ge⟩
  obtain ⟨z, ht, hz⟩ := F.remove_one h
  obtain ⟨y, hfit, hy⟩ := clip N z
  exact ⟨y, hfit, hy.trans hz⟩
termination_by ∑ i, x i

theorem exists_fit (N : ℕ) : ∃ d, ∃ x, F.Fits N x ∧ d = F.holes N x :=
  ⟨_, 0, F.fits_zero N, rfl⟩

def gap (N : ℕ) : ℕ := by
  classical
  exact Nat.find (F.exists_fit N)

theorem gap_min (N : ℕ) :
    IsLeast {v | ∃ x, F.Fits N x ∧ v = F.holes N x} (F.gap N) := by
  classical
  exact ⟨Nat.find_spec (F.exists_fit N), fun _ h ↦ Nat.find_min' (F.exists_fit N) h⟩

theorem price_min (N : ℕ) :
    IsLeast {v | ∃ x, (∀ i, x i ≤ N) ∧ v = F.price N x} (F.gap N) := by
  constructor
  · obtain ⟨x, hx, he⟩ := (F.gap_min N).1
    exact ⟨x, F.size_le hx, he.trans (F.price_of_fits hx).symm⟩
  · rintro _ ⟨x, _, rfl⟩
    obtain ⟨y, hy, hv⟩ := F.clip N x
    exact ((F.gap_min N).2 ⟨y, hy, rfl⟩).trans hv

theorem zero_iff (N : ℕ) :
    F.gap N = 0 ↔ ∃ x, (∑ i, x i) ≤ F.width * N ∧ ∀ e, F.used x e = N := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := (F.gap_min N).1
    refine ⟨x, hx.1, ?_⟩
    intro e
    have hle : N - F.used x e ≤ F.holes N x :=
      single_le_sum (f := fun t ↦ N - F.used x t) (fun _ _ ↦ Nat.zero_le _) (mem_univ e)
    have := hx.2 e
    omega
  · rintro ⟨x, hs, he⟩
    have hx : F.Fits N x := ⟨hs, fun e ↦ (he e).le⟩
    exact Nat.eq_zero_of_le_zero ((F.gap_min N).2 ⟨x, hx, by simp [holes, he]⟩)

omit [Fintype α] in
theorem used_direct (e : α) : Direct.{u} (fun _ x ↦ F.used x e) := by
  apply direct_sum univ (fun i _ x ↦ if e ∈ F.patterns i then x i else 0)
  intro i
  by_cases h : e ∈ F.patterns i
  · simpa only [if_pos h] using (direct_var.{u} i)
  · simpa only [if_neg h] using (direct_zero.{u} β)

theorem price_program : Program.{u} F.price := by
  have h₁ : Program.{u} F.holes :=
    program_sum univ (fun e N x ↦ N - F.used x e) (fun e ↦ (direct_size β).sub (F.used_direct e))
  have h₂ : Program.{u} (fun N x ↦ ∑ e, (F.used x e - N)) :=
    program_sum univ _ (fun e ↦ (F.used_direct e).sub (direct_size β))
  have ht : Direct.{u} (fun _ x ↦ ∑ i : β, x i) :=
    direct_sum univ (fun i _ x ↦ x i) direct_var
  have h₃ := ht.sub ((direct_size β).mul F.width)
  exact h₁.add ((h₃.add h₂).mul (Fintype.card α))

theorem packing_profile : PolynomialProfile.{u} F.gap :=
  F.price_program.minimum _ (fun N _ ↦ F.price_min N)

end Family
end
end Profile
