import Arithmetic.Rank.Pairs.RankFourOrder
import Mathlib.FieldTheory.Finite.GaloisField

/-!
A Singer cycle has no proper nonzero invariant subspace. It can be
constructed at every positive dimension over a fixed finite field.
-/
noncomputable section
namespace RankFour
open Matrix Module
open scoped Matrix
variable {D K : Type} [Field K] [Fintype D]

def Transitive (M : Matrix D D K) := ∀ x : D → K, x ≠ 0 → ∀ y : D → K, y ≠ 0 →
  ∃ k : ℕ, M.mulVec^[k] x = y

def Simple (M : Matrix D D K) : Prop :=
  ∀ W : Submodule K (D → K), (∀ x ∈ W, M *ᵥ x ∈ W) →
    ∀ x ∈ W, x ≠ 0 → ∀ y, y ∈ W

theorem Transitive.simple {M : Matrix D D K} (h : Transitive M) : Simple M := by
  intro W hw x hx hn y
  by_cases hy : y = 0
  · exact hy ▸ W.zero_mem
  obtain ⟨k,rfl⟩ := h x hn y hy
  clear hy
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hw _ ih

theorem no_eigenvector {M : Matrix D D K} (h : Simple M) (hd : 1 < Fintype.card D)
    (c : K) {x : D → K} (hx : M *ᵥ x = c • x) : x = 0 := by
  by_contra hn
  have hs : (⊤ : Submodule K (D → K)) ≤ Submodule.span K {x} := by
    intro y _
    apply h _ _ x (Submodule.mem_span_singleton_self _) hn y
    intro v hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [mulVec_smul,hx,smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have he := Submodule.finrank_mono hs
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,finrank_span_singleton hn] at he
  exact hd.not_ge he

variable [DecidableEq D]
theorem orbit_position {M : Matrix D D K} (h : Simple M) (hd : 1 < Fintype.card D) :
    Position M := by
  constructor
  · rw [← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective M.mulVecLin
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    exact no_eigenvector h hd 0 (by rw [zero_smul]; exact hx)
  · rw [← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective (M-1).mulVecLin
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    rw [Matrix.mulVecLin_apply,Matrix.sub_mulVec,one_mulVec,sub_eq_zero] at hx
    exact no_eigenvector h hd 1 (by rwa [one_smul])

theorem Transitive.square {M : Matrix D D K} (h : Transitive M) (hd : 1 < Fintype.card D) :
    Simple (M*M) := by
  intro W hw x hx hn
  have half (y : D → K) : y ∈ W ∨ M *ᵥ y ∈ W := by
    by_cases hy : y = 0
    · exact Or.inl (hy ▸ W.zero_mem)
    obtain ⟨k,rfl⟩ := h x hn y hy
    clear hy
    induction k with
    | zero => exact Or.inl hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.elim (fun hm => Or.inr (by rw [mulVec_mulVec]; exact hw _ hm)) Or.inl
  by_cases ha : ∀ y, y ∈ W
  · exact ha
  obtain ⟨z,hz⟩ := not_forall.mp ha
  have hMz := (half z).resolve_left hz
  intro y
  obtain ⟨u,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (orbit_position h.simple hd).1 y
  by_cases hu : u ∈ W
  · have huv : z+u ∉ W := fun e => hz (by simpa using W.sub_mem e hu)
    have hh := (half (z+u)).resolve_left huv
    rw [mulVec_add] at hh
    simpa using W.sub_mem hh hMz
  · exact (half u).resolve_left hu

theorem field_cycle (n : ℕ) (L : Type) [Field L] [Finite L] [Algebra K L]
    (e : L ≃ₗ[K] (Fin n → K)) : ∃ M : Matrix (Fin n) (Fin n) K, Transitive M := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := Lˣ)
  let M := (e.conj (LinearMap.mul K L g.val)).toMatrix'
  have h (v : L) : M *ᵥ e v = e (g.val * v) := by
    rw [show M = _ from rfl,LinearMap.toMatrix'_mulVec]
    simp [LinearEquiv.conj_apply]
  have hk (v : L) (k : ℕ) : M.mulVec^[k] (e v) = e (g.val^k * v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,h,pow_succ',mul_assoc]
  refine ⟨M,?_⟩
  intro x hx y hy
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  have hu : u ≠ 0 := fun h => hx (h ▸ map_zero e)
  have hv : v ≠ 0 := fun h => hy (h ▸ map_zero e)
  obtain ⟨k,hk'⟩ := hg (Units.mk0 (v/u) (div_ne_zero hv hu))
  have he : g.val^k = v/u := by simpa using congrArg Units.val hk'
  exact ⟨k,by rw [hk,he,div_mul_cancel₀ _ hu]⟩

theorem singer (n : ℕ) (hn : n ≠ 0) :
    ∃ M : Matrix (Fin n) (Fin n) (ZMod 3), Transitive M :=
  field_cycle n (GaloisField 3 n)
    (LinearEquiv.ofFinrankEq _ _ (by rw [GaloisField.finrank _ hn,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]))

end RankFour
