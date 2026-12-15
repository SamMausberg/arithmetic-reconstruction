import Arithmetic.Rank.Machines.RankClockLayout
import Arithmetic.Rank.Machines.RankClockLower

/-!
The finite-prefix scores approach the explicit transcendental bound.
-/
namespace RankClock
open LinearMap Module
noncomputable section
variable {K I : Type*} [Field K] [CharZero K]

namespace Layout
variable (l : Layout I)

theorem read_zero_mem (x : I → K) :
    x ∈ (l.system (K := K)).reader 0 ↔ ∀ i, l.q i ≠ some 0 → x i = 0 := by
  simp only [System.reader, Submodule.mem_inf, mem_fixed,mem_eig,Nat.cast_zero,zero_smul]
  change diag (mask l.q) x = x ∧ diag (timeVal ∘ l.q) x = 0 ↔ _
  constructor
  · rintro ⟨ha,hb⟩ i h
    have h₁ := congrFun ha i
    have h₂ := congrFun hb i
    cases hi : l.q i with
    | none => simpa [mask,hi] using h₁.symm
    | some j =>
      have hj : j ≠ 0 := by rintro rfl; exact h hi
      have he : (j:K)*x i = 0 := by simpa [hi,timeVal] using h₂
      exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hj)
  · intro h
    constructor <;> funext i <;> by_cases hi : l.q i = some 0
    · simp [mask,hi]
    · simp [h i hi]
    · simp [timeVal,hi]
    · simp [h i hi]

theorem read_zero_count (K : Type*) [Field K] [CharZero K] [Fintype I] :
    (l.system (K := K)).v 0 = count l.q 0 := by
  let T := {i : I // l.q i = some 0}
  let e : T ↪ I := Function.Embedding.subtype _
  let f : (T → K) →ₗ[K] (I → K) := route (Function.Embedding.refl T) e
  have hf (x : T → K) (t : T) : f x (e t) = x t := route_hit _ _ _ _
  have hi : Function.Injective f := by
    intro x y h
    funext t
    rw [← hf x t,← hf y t,h]
  have hr : LinearMap.range f = (l.system (K := K)).reader 0 := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      apply (l.read_zero_mem _).mpr
      intro i h
      exact route_miss _ _ _ _ (by rintro ⟨t,rfl⟩; exact h t.2)
    · intro x h
      refine ⟨x ∘ e,?_⟩
      funext i
      by_cases hq : l.q i = some 0
      · exact hf (x ∘ e) ⟨i,hq⟩
      · rw [(l.read_zero_mem x).mp h i hq]
        exact route_miss _ _ _ _ (by rintro ⟨t,rfl⟩; exact hq t.2)
  rw [System.v,←hr,LinearMap.finrank_range_of_inj hi,finrank_pi]
  rfl

end Layout

variable (K : Type*) [Field K]

def costs (K : Type*) [Field K] : Set ℝ :=
  {w | ∃ n : ℕ, 0 < n ∧ ∃ s : System K (Fin n → K), w = s.score}

variable [CharZero K]

theorem exact_reward (k : ℕ) : 1 - reward k ∈ costs K := by
  obtain ⟨l,hl⟩ := layout_exists k
  have hp : 0 < total k := by unfold total; positivity
  refine ⟨total k,hp,l.system (K := K),?_⟩
  have hz : (l.system (K := K)).loss = 0 := by
    rw [System.loss]
    change _ - finrank K (⊤ : Submodule K (Fin (total k) → K)) = 0
    rw [finrank_top,Nat.sub_self]
  have hb := (l.system (K := K)).v_bound 0
  have hpos : 0 < (total k:ℝ) := Nat.cast_pos.mpr hp
  rw [System.score,System.rawCost,hz,mul_zero,add_zero,Nat.cast_sub hb,
    l.read_zero_count K,hl,read_zero,finrank_pi,Fintype.card_fin,
    eq_div_iff hpos.ne']
  ring

theorem strict_cost {w : ℝ} (h : w ∈ costs K) : 1 - γ < w := by
  obtain ⟨n,hn,s,rfl⟩ := h
  exact s.strict_bound (by simpa [finrank_pi] using hn)

/-- The value is 5/4 minus the base-four Liouville number. -/
theorem clock_infimum :
    IsGLB (costs K) (1 - γ) ∧ (1 - γ) ∉ costs K ∧ Transcendental ℤ (1 - γ) := by
  refine ⟨⟨?_,?_⟩,?_,reward_transcendental⟩
  · intro w hw
    exact (strict_cost K hw).le
  · intro v hv
    by_contra! h
    obtain ⟨k,hk⟩ := reward_approach (v := 1-v) (by linarith only [h])
    have he := hv (exact_reward K k)
    linarith only [hk,he]
  · intro h
    exact (lt_irrefl _) (strict_cost K h)

end
end RankClock
