import Arithmetic.Bases.RepeatedPoints.RotaFullSteady

/-! A template of quotas satisfying the required estimates. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

theorem template (X : Config M B n d L h k m) : Nonempty (Template X) := by
  obtain ⟨g,hg⟩ := X.fair
  refine ⟨{
    S := X.menu g
    q := X.quota g
    v := X.nominal g
    w := X.pilot g
    many := fun p ↦ by rw [X.menu_size]; exact X.free_many p
    small := X.menu_all g
    bounds := fun p _ ↦ X.quota_le g p
    mandatory := fun p _ hu s hs ↦ by simp [Config.quota,hu,hs]
    ultra_full := fun p _ ↦ X.quota_full g p
    reserve := X.quota_zero g
    plenty := fun _ _ hu ↦ X.quota_rest g hu
    ultra_all := fun p _ hu ↦ by simpa [Config.quota,hu] using X.target_total hu
    v_total := fun p _ ↦ X.nominal_total g p
    v_lower := fun p _ s ↦ (X.nominal_range g p s).1
    v_upper := fun p _ s ↦ (X.nominal_range g p s).2
    v_equal := X.nominal_equal g
    v_fixed := X.nominal_fixed g
    w_total := fun i p _ ↦ X.pilot_total g i p
    w_zero := fun i p s hs ↦ by simp [Config.pilot,hs]
    w_bound := fun i p _ ↦ X.pilot_range g i p
    w_close := fun i h p _ ↦ X.pilot_inactive g i h p
    steady := fun i ↦ X.steady_pilot g hg i _ (.inl rfl)
    steady_eligible := fun i ↦ X.steady_pilot g hg i _ (.inr rfl)
    active_load := hg.load
    pairs := hg.pairs
  }⟩

end Rota.Full
