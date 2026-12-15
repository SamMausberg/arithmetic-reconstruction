import Arithmetic.Bases.RepeatedPoints.RotaFullTrim

/-! Assemble the active allocation from the simultaneous sample. -/

noncomputable section
open scoped Classical Rota.Full.Pick.Sampling
open Set Rota.Girth
namespace Rota.Full
open Pick

variable {β ι : Type*} [Fintype β] [Fintype ι]
    {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

theorem active (cut : CutAssertion β ι) (X : Config M B n d L h k m) (Y : Template X) :
    ∃ Z, Active X Y Z := by
  have H := (enough_often X Y).pair ((many_pairs_often X Y).pair
    ((tracks_often X Y).pair (often_cuts X Y cut)))
  obtain ⟨g,hg,he,hp,ht,hc⟩ := H.pick (by have := X.par.nbig; omega)
  have hs := indep_mass_pos (draw X Y) g hg
  obtain ⟨Z,hZ⟩ := save X he
  refine ⟨Z,?_,hZ.count,trimmed_steady X Y hZ he ht,?_,spread_of_flags X Y hZ.retains hc⟩
  · intro i p s hz
    obtain ⟨hi,hm,ho⟩ := hZ.offered i p s hz
    exact ⟨hm,hi,(X.eligible_info hm).2.1,offer_allowed X Y (i,p) (hs _) ho⟩
  · intro i s t
    refine (hp i s t).trans (Nat.mul_le_mul_left _ (ncard_le_ncard ?_))
    rintro p ⟨⟨hb,hf⟩,hn⟩
    exact ⟨hb,Classical.byContradiction fun hu ↦ (taken_sub X hZ i hu).2 hn,hf⟩

end Rota.Full
