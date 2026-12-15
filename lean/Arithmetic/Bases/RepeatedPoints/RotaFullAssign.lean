import Arithmetic.Bases.RepeatedPoints.RotaFullPush

/-! Real marginals, arbitrary nonnegative integral capacities, and
support constrained to the given positive cells. -/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Full
open Girth

variable {α Ω : Type*} [Fintype α] [Fintype Ω]

omit [Fintype α] [Fintype Ω] in
theorem quotas {c : Ω → ℕ} (e : α ≃ (Σ j, Fin (c j))) (j : Ω) :
    {i | (e i).1 = j}.ncard = c j := by
  let v : Fin (c j) → α := fun k => e.symm ⟨j,k⟩
  have he : {i | (e i).1 = j} = Set.range v := by
    ext i
    constructor
    · intro hi
      change (e i).1 = j at hi
      subst j
      exact ⟨(e i).2,e.symm_apply_apply i⟩
    rintro ⟨k,rfl⟩
    simp [v]
  have hi : Function.Injective v := by
    intro a b h
    have hh : (⟨j,a⟩ : Σ j, Fin (c j)) = ⟨j,b⟩ := e.symm.injective h
    simpa using hh
  rw [he,Set.ncard_range_of_injective hi,Nat.card_fin]

theorem assign (w : α → Ω → ℝ) (c : Ω → ℕ) (hn : ∀ i j, 0 ≤ w i j)
    (hr : ∀ i, ∑ j, w i j = 1) (hc : ∀ j, ∑ i, w i j = c j) :
    ∃ D : Law (α → Ω), (∀ f, 0 < D.mass f →
      (∀ i, 0 < w i (f i)) ∧ ∀ j, {i | f i = j}.ncard = c j) ∧
      ∀ i j, D.prob (fun f => f i = j) = w i j := by
  have he : Fintype.card α = Fintype.card (Σ j, Fin (c j)) := by
    have he' : (Fintype.card α : ℝ) = ∑ j, (c j : ℝ) := by
      calc
        _ = ∑ i, ∑ j, w i j := by simp [hr]
        _ = _ := by rw [sum_comm]; simp [hc]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact_mod_cast he'
  let e := Fintype.equivOfCardEq he
  let g (k : α) := (e k).1
  let z (i : α) (j : Ω) := w i j / c j
  have hz (i : α) (j : Ω) : c j * z i j = w i j := by
    by_cases hp : c j = 0
    · have hi := hc j
      rw [hp,Nat.cast_zero] at hi
      have hw := (sum_eq_zero_iff_of_nonneg (fun a _ => hn a j)).mp hi i (mem_univ _)
      simp [hp,hw]
    exact mul_div_cancel₀ _ (by exact_mod_cast hp)
  let A : Matrix α α ℝ := Matrix.of fun i k => z i (g k)
  have hA (i k) : 0 ≤ A i k := div_nonneg (hn _ _) (by positivity)
  have hR (i) : ∑ k, A i k = 1 := by
    change (∑ k, z i (e k).1) = 1
    rw [Equiv.sum_comp e (fun x => z i x.1),Fintype.sum_sigma]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hz,hr]
  have hC (k) : ∑ i, A i k = 1 := by
    have hp : 0 < c (g k) := Nat.lt_of_le_of_lt (Nat.zero_le _) (e k).2.isLt
    simp only [A,Matrix.of_apply,z,← sum_div,hc]
    exact div_self (by positivity)
  obtain ⟨D,hD⟩ := stochastic A hA hR hC
  let f (p : Equiv.Perm α) (i : α) := g (p i)
  let L := push D f
  have hp (i : α) (j : Ω) : L.prob (fun u => u i = j) = w i j := by
    unfold L f
    rw [push_prob,prob_compose]
    simp only [hD,A,Matrix.of_apply]
    unfold g
    rw [Equiv.sum_comp e (fun x => if x.1 = j then z i x.1 else 0),Fintype.sum_sigma]
    simp [hz]
  refine ⟨L,fun u hu => ⟨?_,?_⟩,hp⟩
  · intro i
    rw [← hp]
    exact lt_of_lt_of_le hu (prob_lower L _ u rfl)
  obtain ⟨p,rfl⟩ := push_range D f u hu
  exact fun j => quotas (p.trans e) j

end Rota.Full
