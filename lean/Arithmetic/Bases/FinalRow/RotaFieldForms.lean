import Arithmetic.Bases.FinalRow.RotaFieldFormCert

/-! Recover the diagonal and off-diagonal projector equations when
    two is nonzero. In characteristic two the split form alone gives
    every off-diagonal rectangle. -/
open Matrix
open scoped Classical
noncomputable section
namespace Rota.Field5

variable {K : Type*} [Field K] {A B : Mat K}

namespace Cert

lemma off_eq (A B : Mat K) : value A B offTarget = 32 * (A 0 1 * B 1 0) := by
  simp [value,offTarget,Fin.sum_univ_five]

lemma diag_eq (A B : Mat K) :
    value A B diagTarget = 32 * ((A 0 0 - A 1 1) * (B 0 0 - B 1 1)) := by
  simp +decide [value,diagTarget,Fin.sum_univ_five]
  ring

lemma vanish
    (hs : ∀ p : Perm, sForm (A.submatrix p p) (B.submatrix p p) = 0)
    (ht : ∀ p : Perm, tForm (A.submatrix p p) (B.submatrix p p) = 0)
    (h2 : (2:K) ≠ 0) :
    (A 0 0 - A 1 1) * (B 0 0 - B 1 1) = 0 ∧ A 0 1 * B 1 0 = 0 := by
  have h₁ := zero hs ht diag
  have h₂ := zero hs ht off
  rw [check_diag,diag_eq] at h₁
  rw [check_off,off_eq] at h₂
  have h32 : (32:K) ≠ 0 := by rw [show (32:K) = 2^5 by norm_num]; exact pow_ne_zero _ h2
  exact ⟨(mul_eq_zero.mp h₁).resolve_left h32,(mul_eq_zero.mp h₂).resolve_left h32⟩

lemma rect (h : sForm A B = 0) (h2 : (2:K) = 0) :
    mix A B 2 0 + mix A B 3 1 = mix A B 2 1 + mix A B 3 0 := by
  have h4 : (4:K) = 0 := by linear_combination 2 * h2
  have h6 : (6:K) = 0 := by linear_combination 3 * h2
  simp only [sForm,h2,h4,h6,zero_mul,add_zero,sub_zero] at h
  simp only [mix,Matrix.of_apply]
  linear_combination h - (A 2 2 * B 1 1 + A 2 1 * B 1 2 + A 3 3 * B 0 0 + A 3 0 * B 0 3) * h2

def put (p : Perm) (i x : Idx) := p.trans (Equiv.swap (p i) x)

lemma put_hit (p : Perm) (i x : Idx) : put p i x i = x := Equiv.swap_apply_left _ _

lemma put_old {p : Perm} {i j x y : Idx} (h : p j = y) (hji : j ≠ i) (hyx : y ≠ x) :
    put p i x j = y :=
  (Equiv.swap_apply_of_ne_of_ne (p.injective.ne hji) (h.symm ▸ hyx)).trans h

lemma pair_perm {i j : Idx} (hij : i ≠ j) : ∃ p : Perm, p 0 = i ∧ p 1 = j := by
  let p : Perm := put (Equiv.refl _) 0 i
  exact ⟨put p 1 j,put_old (put_hit _ _ _) (by decide) hij,put_hit _ _ _⟩

lemma four_perm {i k j l : Idx} (hik : i ≠ k) (hjl : j ≠ l)
    (hij : i ≠ j) (hil : i ≠ l) (hkj : k ≠ j) (hkl : k ≠ l) :
    ∃ p : Perm, p 0 = j ∧ p 1 = l ∧ p 2 = i ∧ p 3 = k := by
  obtain ⟨p,h₀,h₁⟩ := pair_perm hjl
  have h₀' : put p 2 i 0 = j := put_old h₀ (by decide) hij.symm
  have h₁' : put p 2 i 1 = l := put_old h₁ (by decide) hil.symm
  exact ⟨put (put p 2 i) 3 k,put_old h₀' (by decide) hkj.symm,
    put_old h₁' (by decide) hkl.symm,put_old (put_hit _ _ _) (by decide) hik,put_hit _ _ _⟩

end Cert

theorem mixed_vanish
    (hs : ∀ p : Perm, sForm (A.submatrix p p) (B.submatrix p p) = 0)
    (ht : ∀ p : Perm, tForm (A.submatrix p p) (B.submatrix p p) = 0)
    (h2 : (2:K) ≠ 0) :
    (∀ i j, (A i i - A j j) * (B i i - B j j) = 0) ∧ ∀ i j, i ≠ j → A i j * B j i = 0 := by
  have hh (i j : Idx) (hij : i ≠ j) :
      (A i i - A j j) * (B i i - B j j) = 0 ∧ A i j * B j i = 0 := by
    obtain ⟨p,h₀,h₁⟩ := Cert.pair_perm hij
    have he := Cert.vanish (A := A.submatrix p p) (B := B.submatrix p p)
      (fun q ↦ hs (q.trans p)) (fun q ↦ ht (q.trans p)) h2
    simpa only [Matrix.submatrix_apply,h₀,h₁] using he
  refine ⟨?_,fun i j h ↦ (hh i j h).2⟩
  intro i j
  by_cases h : i = j
  · simp [h]
  exact (hh i j h).1

theorem mixed_rect
    (hs : ∀ p : Perm, sForm (A.submatrix p p) (B.submatrix p p) = 0)
    (h2 : (2:K) = 0) : Rectangle (mix A B) := by
  intro i k j l hij hil hkj hkl
  by_cases hik : i = k
  · rw [hik,add_comm]
  by_cases hjl : j = l
  · rw [hjl]
  obtain ⟨p,h₀,h₁,h₂,h₃⟩ := Cert.four_perm hik hjl hij hil hkj hkl
  simpa only [mix,Matrix.of_apply,Matrix.submatrix_apply,h₀,h₁,h₂,h₃] using Cert.rect (hs p) h2

end Rota.Field5
