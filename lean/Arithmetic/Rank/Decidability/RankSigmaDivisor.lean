import Arithmetic.Rank.Decidability.RankSigmaLimit
import Arithmetic.Rank.Decidability.RankSigmaComplete

/-!
A terminal firing at index j makes the exact reduced denominator
4^(j+1). Over an infinite field the prefix model achieves that very
size, after flattening to the coded polynomial problem.
-/
namespace RankUniversal
open NCPoly
noncomputable section

theorem reduced_denominator {q k r n B : ℕ} (hn : 0 < n)
    (hc : Nat.Coprime (4^k) q)
    (h : (r:ℝ)/n = (B:ℝ) + (1-(q:ℝ)/4^k)) : 4^k ∣ n := by
  apply hc.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (show 4^k ∣ r*4^k from dvd_mul_left _ _)).mpr
  have he : q*n + r*4^k = ((B+1)*n)*4^k := by
    have he' : (q:ℝ)*n + r*4^k = (((B:ℝ)+1)*n)*4^k := by
      field_simp at h
      linarith only [h]
    exact_mod_cast he'
  rw [he]
  exact dvd_mul_left _ _

namespace Box

theorem Last.value {ι : Type*} {p : Machine ι} {j : ℕ} (h : Last p j) :
    p.value = p.reward (j+1) := by
  refine le_antisymm (p.value_lub.2 ?_) (p.error_bound _).1
  rintro _ ⟨k,rfl⟩
  exact p.no_emission (fun i hi _ => h.2 i hi)

theorem Last.divisor {d : Box Unit} {e j : ℕ} (h : Last (d.closed e).slow j)
    {r n : ℕ} (B : ℕ) (hn : 0 < n)
    (he : (r:ℝ)/n = (B:ℝ)+(1-(d.closed e).slow.value)) :
    4^(j+1) ∣ n := by
  rw [h.value,d.reward_eq] at he
  refine reduced_denominator hn ?_ he
  apply Nat.Coprime.pow_left
  rw [numerator,h.1,Nat.coprime_mul_left_add_right]
  decide

end Box

def Realizes {ι σ τ : Type*} [Fintype τ] (K : Type*) [Field K]
    (F : Matrix σ τ (Expr ι)) (x : ℝ) (n : ℕ) :=
  ∃ X : ι → Matrix (Fin n) (Fin n) K, x = (NCPoly.rank F X:ℝ)/n

theorem prefix_realized {ι : Type*} (p : Machine ι) (K : Type*) [Field K] [Infinite K]
    (k : ℕ) : Realizes K (Polynomial.objective p) (1-p.reward k) (4^k) := by
  obtain ⟨t⟩ := tag_exists K k
  obtain ⟨s,hg,hs⟩ := exact_reward p t
  change Realizes K _ _ (RankClock.total k)
  refine ⟨matrices (Polynomial.encode s),?_⟩
  rw [Polynomial.encoded_rank p s hg,←hs,System.score,Module.finrank_pi,Fintype.card_fin]

namespace Postfix
variable {ι σ τ : Type*} [Fintype σ] [Fintype τ]

theorem data_realizes (cap : ℕ) (u : ι → ℕ) (F : Matrix σ τ (Expr ι))
    {a : List σ} {b : List τ} (ha : Covers a) (hb : Covers b)
    (hu : Function.Injective (fun i => index cap (u i))) {K : Type*} [Field K]
    {x : ℝ} {n : ℕ} (h : Realizes K F x n) : Realizes K (matrix (data cap u F a b)) x n := by
  obtain ⟨X,rfl⟩ := h
  let Y := Function.extend (fun i => index cap (u i)) X 0
  have he : (fun i => Y (index cap (u i))) = X :=
    funext fun i => hu.extend_apply X 0 i
  exact ⟨Y,by rw [data_rank cap u F ha hb,he]⟩

open Polynomial Machine
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2000 in
theorem reduced_realizes (d : Box Unit) (K : Type*) [Field K] [Infinite K] (e k : ℕ) :
    Realizes K (matrix ((Block.objective d).instanceData e))
      (1-(d.closed e).slow.reward k) (4^k) := by
  classical
  let r : List (Rows (Source d e)) := (Block.objective d).rows e
  let c : List Cols := (Block.objective d).cols
  have hr : Covers r := (Block.objective d).row_cover e
  have hc : Covers c := (Block.objective d).col_cover
  exact data_realizes (cap d e) (name d e) (d.problem e) hr hc (distinct d e)
    (prefix_realized _ K k)

end Postfix
end
end RankUniversal
