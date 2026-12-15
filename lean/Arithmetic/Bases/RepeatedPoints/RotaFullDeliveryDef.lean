import Arithmetic.Bases.RepeatedPoints.RotaFullTemplates

/-! Independent laws enforcing the passive universal and ultra quotas. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

structure Delivery (X : Config M B n d L h k m) (Y : Template X)
    (Z : Action β ι L h) where
  law : β → Law (ι → Option (Block L h))
  f : ι → β → Block L h → ℝ
  assigned : ∀ p g, 0 < (law p).mass g → ∀ i s, g i = some s →
    p ∈ remainder B Z i ∧ s ∈ X.passive i ∧ ¬ flexible X Y.S p s
  missing : ∀ p g, 0 < (law p).mass g → ∀ i, p ∈ remainder B Z i →
    g i = Option.none → X.smallPoint p
  count : ∀ p g, 0 < (law p).mass g → ∀ s, {i | g i = some s}.ncard =
    if p ∈ X.W then 0 else Y.q p s
  room : ∀ i, ∀ p ∈ remainder B Z i, X.smallPoint p →
    1 / (L:ℝ)^6 ≤ (law p).prob (fun g ↦ g i = Option.none)
  none : ∀ i p s, ¬ (p ∈ remainder B Z i ∧ s ∈ X.passive i ∧ flexible X Y.S p s) →
    f i p s = 0
  range : ∀ i, ∀ p ∈ remainder B Z i, ∀ s ∈ X.passive i, flexible X Y.S p s →
    1/(10*(k:ℝ)) ≤ f i p s ∧ f i p s ≤ 100*(L:ℝ)/k
  total : ∀ i, ∀ p ∈ remainder B Z i, X.smallPoint p → ∑ s, f i p s = 1
  mean : ∀ i, ∀ s ∈ X.passive i,
    |(X.size s:ℝ) - ∑ p ∈ (remainder B Z i).toFinset,
       ((law p).prob (fun g ↦ g i = some s) +
        (law p).prob (fun g ↦ g i = Option.none) * f i p s)| ≤ tol n k L 50

end Rota.Full
