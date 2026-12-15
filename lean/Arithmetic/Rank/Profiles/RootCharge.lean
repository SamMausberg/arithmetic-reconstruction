import Arithmetic.Rank.Profiles.RootBound
import Arithmetic.Rank.Profiles.RootConsistency

/-!
# A uniform bound on the cost of recovering a fitting

All dimensions are finite, with no restriction on the field or the size.
-/
namespace RankGap.Decoder.Layout
open NCPoly Module Transfer
noncomputable section

variable {Γ E σ K : Type*} [Field K] [Fintype Γ] [Fintype E] [Fintype σ]
  (P : Gates Γ E σ) (H : ℕ) {N cost : ℕ}

def error (d : ℕ) : ℕ :=
  readError (Axis P) σ d (2*edgeError (Axis P) d) +
  H*(gateCost P*edgeError (Axis P) d)

theorem linear_error (d : ℕ) : error P H d = error P H 1 * d := by
  unfold error readError spotError edgeError cellError hubError wireError
  ring

theorem charge (h : ∀ (A : Γ → End K (Fin N → K)) (e : ℕ), P.Approx A e →
    cost ≤ (∑ i, rk (A (P.output i))) + H*e) :
    Charge (board P).graph (board P).test σ K N
      (Board.baseline (Axis P) N) cost (error P H 1) := by
  let B := board P
  intro W _ _ _ v hv
  have hn : finrank K (Fin N → K) = N := by simp
  let d := finrank K W - Board.baseline (Axis P) N
  have hd := dim_anchor (B.frame hv)
  rw [hn] at hd
  refine ⟨hd,?_⟩
  intro T _ _ _ Z inj hz
  have hdim : finrank K W =
      Fintype.card (Option (Axis P)) * finrank K (Fin N → K) + d := by
    rw [hn]
    exact (Nat.add_sub_of_le hd).symm
  letI : Nontrivial (Axis P) := ⟨.inr false,.inr true,by simp⟩
  obtain ⟨O⟩ := (B.frame hv).orient hdim
  obtain ⟨R⟩ := has_reversal O.p O.pid
  have ha := B.approx hv O R hdim
  let A := master (B.X hv O R)
  have hc := h A _ (recovered P ha)
  have hr := B.rank_bound hv O R Z hz hdim inj (A := fun i => A (P.output i))
    (fun i => row_match P ha (.inr i) (P.output i))
    (fun i => col_match P ha (showAt i) (P.output i))
  rw [hn] at hr
  change _ ≤ _ + error P H 1 * d
  rw [← linear_error]
  unfold error
  exact (Nat.add_le_add_left hc _).trans (by
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact Nat.add_le_add_right hr _)

end
end RankGap.Decoder.Layout
