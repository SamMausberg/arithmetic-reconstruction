import Arithmetic.Rank.Profiles.RootRealSafe

/-!
# Exact upper bound and optimality for a charged board

The simultaneous real model and the product of the observed kernels
give the upper bound. The geometric charge hypothesis is needed only for
the converse inequality. A coordinate version is provided for block rank
factorizations.
-/

namespace RankGap.Decoder.Board

open Module Transfer Graph922 Observation

noncomputable section

variable {Γ I U J σ K : Type*} [Field K] [Fintype I] [Fintype U] [Fintype J]
  [Fintype σ] (B : Board Γ I U J σ) {N cost C k : ℕ}
  (X : U → Γ → End K (Fin N → K)) (Y : J → Γ → End K (Fin N → K))

theorem upper_projection
    (charge : Charge B.graph B.test σ K N (baseline I N) cost C)
    (hk : C < k) (sat : B.Sat X Y)
    (E : σ → End K (Fin N → K)) (idE : ∀ i, E i * E i = E i)
    (hRow : ∀ i, X (B.reader i) (B.output i) = E i)
    (hCol : ∀ i, Y (B.writer i) (B.output i) = E i)
    (hcost : ∑ i, rk (E i) = cost) :
    IsLeast (rankSet K (amplify B.graph B.test σ (Fin k)) N) (k * baseline I N + cost) := by
  classical
  have dim : finrank K (Option I → Fin N → K) = baseline I N := by
    rw [finrank_pi_fintype]
    simp [baseline]
  have rest : finrank K (Free E) + cost = Fintype.card σ * N := by
    rw [← hcost,dimension,finrank_pi,Fintype.card_fin]
  exact amplify_profile charge hk (B.real X Y) (B.real_matches X Y sat)
    (objective E idE (B.spotAxis K (Fin N → K)) B.spots_off)
    (B.real_hits X Y E idE hRow hCol) dim rest

theorem upper
    (charge : Charge B.graph B.test σ K N (baseline I N) cost C)
    (hk : C < k) (sat : B.Sat X Y)
    {m : σ → ℕ} (_hm : ∀ i, m i ≤ N)
    (hRow : ∀ i (x : Fin N → K) (b : Fin N),
      X (B.reader i) (B.output i) x b = if b.val < m i then x b else 0)
    (hCol : ∀ i (x : Fin N → K) (b : Fin N),
      Y (B.writer i) (B.output i) x b = if b.val < m i then x b else 0)
    (hcost : ∑ i, rk (X (B.reader i) (B.output i)) = cost) :
    IsLeast (rankSet K (amplify B.graph B.test σ (Fin k)) N) (k * baseline I N + cost) := by
  refine B.upper_projection X Y charge hk sat (fun i => X (B.reader i) (B.output i))
    ?_ (fun _ => rfl) ?_ hcost
  · intro i
    apply LinearMap.ext
    intro x
    funext b
    by_cases h : b.val < m i <;> simp [Module.End.mul_apply,hRow,h]
  · intro i
    apply LinearMap.ext
    intro x
    funext b
    rw [hRow,hCol]

end
end RankGap.Decoder.Board
