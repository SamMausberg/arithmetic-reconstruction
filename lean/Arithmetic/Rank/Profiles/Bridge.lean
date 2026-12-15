import Arithmetic.Bases.Reserves.RiverFractionReserve
import Arithmetic.Rank.Profiles.RootProfiles
import Arithmetic.Rank.Ternary.TriProfiles
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.ContinuousOn
import Mathlib.LinearAlgebra.Basis.VectorSpace
open scoped Classical
noncomputable section
open Rota Rota.Girth Rota.Girth.River Rota.Girth.River.Fraction
open RankGap.Graph922

/-!
# One graph, an exact profile and an attained integer slope

An interface between the fractional reserve theorem and the profile
compiler, with no assumptions on the field of the resulting graph.
-/
namespace FiniteWitness

/-- Rationalize finitely many nonnegative real weights while preserving
all their rational linear relations with the constant 1. -/
theorem rational_functional {β : Type} [Fintype β] (w : β → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ i, 0 ≤ f (w i) := by
  let I := Module.Free.ChooseBasisIndex ℚ ℝ
  let b : Module.Basis I ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  let A (x : ℝ) : Set (I → ℝ) := {g | 0 < b.constr ℚ g x}
  have op (x : ℝ) : IsOpen (A x) := by
    apply isOpen_lt continuous_const
    simp only [Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
    exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)
  have eq : b.constr ℚ (fun i => b i) = LinearMap.id :=
    b.constr_self ℚ (LinearMap.id : ℝ →ₗ[ℚ] ℝ)
  have ok (x : ℝ) (hx : 0 < x) : (fun i => b i) ∈ A x := by
    change 0 < (b.constr ℚ (fun i => b i)) x
    rwa [eq, LinearMap.id_apply]
  let S := A 1 ∩ ⋂ i : {i // 0 < w i}, A (w i)
  have oo : IsOpen S :=
    (op 1).inter (isOpen_iInter_of_finite fun _ => op _)
  have ne : S.Nonempty :=
    ⟨fun i => b i, ok 1 one_pos, Set.mem_iInter.mpr fun i => ok _ i.property⟩
  have dense : DenseRange (Pi.map (fun _ : I => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨g,hg⟩ := dense.exists_mem_open oo ne
  let F : ℝ →ₗ[ℚ] ℚ := b.constr ℚ g
  have pos (x : ℝ) (hx : (Pi.map (fun _ : I => ((↑) : ℚ → ℝ)) g) ∈ A x) :
      0 < F x := by
    have h : ((F x : ℚ) : ℝ) = b.constr ℚ (Pi.map (fun _ : I => ((↑) : ℚ → ℝ)) g) x := by
      simp [F, Module.Basis.constr_apply, Finsupp.sum, Rat.cast_sum, Rat.smul_def, Pi.map]
    rw [← Rat.cast_pos (K := ℝ), h]
    exact hx
  have hp := pos 1 hg.1
  refine ⟨(F 1)⁻¹ • F, ?_, ?_⟩
  · simp [hp.ne']
  intro i
  simp only [LinearMap.smul_apply,smul_eq_mul]
  apply mul_nonneg (inv_nonneg.mpr hp.le)
  rcases (hw i).eq_or_lt with h|h
  · simp [← h]
  exact (pos _ (Set.mem_iInter.mp hg.2 ⟨i,h⟩)).le

/-- Clear the denominators simultaneously, retaining the numerator of
each weight as a natural number. -/
theorem clear_denominators {β : Type} [Fintype β] (q : β → ℚ)
    (h : ∀ i, 0 ≤ q i) :
    ∃ N : ℕ, 0 < N ∧ ∃ a : β → ℕ, ∀ i, (a i : ℚ) = q i * N := by
  let N := ∏ i, (q i).den
  refine ⟨N, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have haux (i : β) : ∃ x : ℕ, (x : ℚ) = q i * N := by
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem (s := Finset.univ)
      (fun j => (q j).den) (Finset.mem_univ i)
    have he : q i * N = (((q i).num * c : ℤ) : ℚ) := by
      change N = (q i).den * c at hc
      rw [hc,Nat.cast_mul,← mul_assoc, Rat.mul_den_eq_num,Int.cast_mul,Int.cast_natCast]
    have hz : 0 ≤ (q i).num * (c : ℤ) := by
      have hw : 0 ≤ q i * (N : ℚ) := mul_nonneg (h i) (Nat.cast_nonneg _)
      rw [he] at hw
      exact_mod_cast hw
    refine ⟨((q i).num * c).toNat, ?_⟩
    rw [he, ← Int.cast_natCast, Int.toNat_of_nonneg hz]
  exact Classical.axiomOfChoice haux

/-- A fractional collection of subsets with constant point coverage one
and integral total mass n clears to a balanced family of nN columns. -/
theorem clear_marginals {α β : Type} [Fintype β] (P : β → Set α) (n : ℕ)
    (w : β → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = n)
    (cover : ∀ e, (∑ i, if e ∈ P i then w i else 0) = 1) :
    ∃ N : ℕ, 0 < N ∧ ∃ a : β → ℕ, (∑ i, a i) = n*N ∧
      ∀ e, (∑ i, if e ∈ P i then a i else 0) = N := by
  obtain ⟨f,h1,hf⟩ := rational_functional w hw
  obtain ⟨N,hN,a,ha⟩ := clear_denominators (fun i => f (w i)) hf
  have ht : f (↑n) = (n : ℚ) := by
    have h := map_nsmul f n (1 : ℝ)
    simpa only [nsmul_eq_mul, h1, mul_one] using h
  refine ⟨N,hN,a,?_,?_⟩
  · apply Nat.cast_injective (R := ℚ)
    simp only [Nat.cast_sum, ha, ← Finset.sum_mul, ← map_sum, total, ht, Nat.cast_mul]
  intro e
  have h : (∑ i, if e ∈ P i then f (w i) else 0) = 1 := by
    simpa only [map_sum,apply_ite f,map_zero,h1] using congrArg f (cover e)
  apply Nat.cast_injective (R := ℚ)
  calc
    _ = (∑ i, if e ∈ P i then f (w i) else 0) * N := by
      rw [Nat.cast_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : e ∈ P i <;> simp [ha,hi]
    _ = _ := by rw [h, one_mul]

universe u
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]
    {M : Matroid α} {c : α → ι}

/-- Matroid intersection with an empty reserve gives real weights.
Rationalization gives one balanced positive integral repetition. -/
theorem balanced (hc : ∀ i, M.IsBase (fiber c i))
    (hr : M.eRank = Fintype.card ι) :
    ∃ N : ℕ, 0 < N ∧ (family M c).Covers N := by
  let n := Fintype.card ι
  have hE : M.E = Set.univ := by
    apply Set.eq_univ_of_forall
    exact fun e => (hc (c e)).subset_ground (show e ∈ fiber c (c e) from rfl)
  have hr' : rk M Set.univ = n := by
    rw [rk, M.eRk_univ_eq, hr]
    simp [n]
  by_cases hn : n = 0
  · refine ⟨1, one_pos, Empty, inferInstance, Empty.elim, by simp, ?_⟩
    intro e
    exact ((Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨c e⟩)).ne' hn).elim
  let B := {U : Set α // Pair.Rainbow M c U}
  have H : Pair.Data M c n := ⟨hE,hr',rfl,hc⟩
  obtain ⟨μ,hμ⟩ := reserve_completion H
    (R := Empty.elim) (τ := Empty) (k := 1) (fun a => a.elim)
    (by simpa using Nat.pos_of_ne_zero hn) (by simp)
  let w : B → ℝ := fun i => (n : ℝ) * μ.mass i
  have hw : ∀ i, 0 ≤ w i := fun i => mul_nonneg (Nat.cast_nonneg _) (μ.nonneg i)
  have total : ∑ i, w i = n := by
    unfold w
    rw [← Finset.mul_sum, μ.total, mul_one]
  have cover (e : α) : (∑ i : B, if e ∈ i.val then w i else 0) = 1 := by
    have h := hμ e
    simp only [Fintype.card_ofIsEmpty, Fintype.sum_empty, Nat.cast_zero, Nat.cast_one, one_mul,
      sub_zero,zero_add, Law.avg, Finset.mul_sum,vec] at h
    simp only [w, mul_ite, mul_zero, mul_one] at h ⊢
    exact h
  obtain ⟨N,hN,a,ha,he⟩ := clear_marginals (fun i : B => i.val) n w hw total cover
  have ne (i : B) : i.val.toFinset.Nonempty := by
    apply Set.toFinset_nonempty.mpr
    have h : i.val.ncard = n := (base_size i.property.base).trans hr'
    exact Set.nonempty_of_ncard_ne_zero (h ▸ hn)
  let pat : B → Pattern M c := fun i => ⟨i.val.toFinset, ne i,
    by simpa using i.property.base.indep, by simpa using i.property.inj⟩
  refine ⟨N,hN, (Σ i, Fin (a i)), inferInstance, fun j => pat j.1, ?_, ?_⟩
  · simpa only [Fintype.card_sigma,Fintype.card_fin] using ha.le
  intro e
  rw [Fintype.sum_sigma, ← he e]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : e ∈ i.val <;> simp [family,pat,h]

/-- The exact rank reduction in Theorem 9.5, now including its slope
and the existence of a common finite attaining size in every field. -/
theorem profile_and_value (hc : ∀ i, M.IsBase (fiber c i))
    (hr : M.eRank = Fintype.card ι) :
    ∃ (β : Type) (_ : Fintype β) (G : SimpleGraph β) (b k : ℕ), 0 < k ∧
      ∀ (K : Type u) [Field K],
        fractionalHaemers K G = b ∧
        (∀ N : ℕ, 0 < N → IsLeast (rankSet K G N) (b*N + (family M c).gap N)) ∧
        (∀ N : ℕ, 0 < N → (b*N ∈ rankSet K G N ↔ (family M c).Covers N)) ∧
        b*k ∈ rankSet K G k ∧
        (b ∈ rankSet K G 1 ↔ RainbowPacking M c) := by
  obtain ⟨k,hk,hcvr⟩ := balanced hc hr
  obtain ⟨β,hβ,G,b,hG⟩ := Rota.graph_square.{u} hc hr
  refine ⟨β,hβ,G,b,k,hk,?_⟩
  intro K _
  obtain ⟨profile,levels,scalar⟩ := hG K
  refine ⟨?_,profile,levels,(levels k hk).mpr hcvr,scalar⟩
  have hz := ((family M c).gap_zero_iff_cover k).mpr hcvr
  have ho : Profile.Optimal (family M c).gap k :=
    ⟨hk, fun n => by rw [hz, zero_mul]; exact Nat.zero_le _⟩
  have hi := (Profile.constant_ratio profile ho).csInf_eq
  simpa only [fractionalHaemers,hz,Nat.cast_zero,zero_div,add_zero] using hi


/-- A simultaneous form of Theorem 9.5. Both graphs attain at the
same positive finite size. The scalar rank tests each say exactly
that the original labelled partition into rainbow bases exists. -/
theorem both_graphs (hc : ∀ i, M.IsBase (fiber c i))
    (hr : M.eRank = Fintype.card ι) :
    ∃ (β γ : Type) (_ : Fintype β) (_ : Fintype γ)
      (G : SimpleGraph β) (H : SimpleGraph γ) (b k : ℕ), 0 < k ∧
      ∀ (K : Type u) [Field K],
        fractionalHaemers K G = b ∧ fractionalHaemers K H = 3 ∧
        b*k ∈ rankSet K G k ∧ 3*k ∈ rankSet K H k ∧
        (b ∈ rankSet K G 1 ↔ RainbowPacking M c) ∧
        (3 ∈ rankSet K H 1 ↔ RainbowPacking M c) ∧
        ∀ N : ℕ, 0 < N →
          IsLeast (rankSet K G N) (b*N + (family M c).gap N) ∧
          IsLeast (rankSet K H N) (3*N + Profile.indicator {t | (family M c).Covers t} N) ∧
          (b*N ∈ rankSet K G N ↔ (family M c).Covers N) ∧
          (3*N ∈ rankSet K H N ↔ (family M c).Covers N) := by
  obtain ⟨β,hβ,G,b,k,hk,hG⟩ := profile_and_value.{u} hc hr
  obtain ⟨γ,hγ,_,H,hH⟩ := Profile.Family.switch.{u} (family M c)
  refine ⟨β,γ,hβ,hγ,G,H,b,k,hk,?_⟩
  intro K _
  obtain ⟨vg,g,l,kg,sg⟩ := hG K
  obtain ⟨vh,h⟩ := hH K
  refine ⟨vg,vh,kg,((h k hk).2).mpr ((l k hk).mp kg),sg,?_,
    fun N hn => ⟨g N hn,(h N hn).1,l N hn,(h N hn).2⟩⟩
  simpa only [Nat.mul_one] using
    ((h 1 one_pos).2.trans ((l 1 one_pos).symm.trans (by simpa only [Nat.mul_one] using sg)))

/-- The elementary obstruction in Section 1. If a group-valued
additive test vanishes on all admissible multiples and two
consecutive multiples occur, the primitive vector passes the test. -/
theorem consecutive_obstruction {A D : Type*} [AddCommMonoid A] [AddCommGroup D]
    (x : A) (allowed : Set A) (L : A →+ D)
    (kills : ∀ y ∈ allowed, L y = 0) {n : ℕ}
    (h₀ : n • x ∈ allowed) (h₁ : (n + 1) • x ∈ allowed) :
    L x = 0 := by
  have h := kills _ h₁
  rwa [succ_nsmul, map_add, kills _ h₀, zero_add] at h

end FiniteWitness
