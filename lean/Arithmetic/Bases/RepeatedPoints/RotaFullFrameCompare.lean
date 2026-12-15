import Arithmetic.Bases.RepeatedPoints.RotaFullFrameWeight

/-! A two-column comparison for a minimum-energy arrangement. -/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Balance

variable {γ ι π : Type*} {b : ℕ}

lemma split_two {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ)
    {c d : α} (hcd : c ≠ d) :
    ∑ e, f e = f c + f d + ∑ e ∈ (Finset.univ.erase c).erase d, f e := by
  rw [add_assoc,Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hcd.symm,Finset.mem_univ d⟩),
    Finset.add_sum_erase _ _ (Finset.mem_univ c)]

lemma compare_two {α : Type*} [Fintype α] {f g : α → ℕ}
    {c d : α} (hcd : c ≠ d) (he : ∀ e, e ≠ c → e ≠ d → f e = g e)
    (h : (∑ e, f e) ≤ ∑ e, g e) : f c + f d ≤ g c + g d := by
  have hh : ∑ e ∈ (Finset.univ.erase c).erase d, f e =
      ∑ e ∈ (Finset.univ.erase c).erase d, g e := by
    refine Finset.sum_congr rfl fun e h ↦ ?_
    rw [Finset.mem_erase,Finset.mem_erase] at h
    exact he e h.2.1 h.1
  rw [split_two f hcd,split_two g hcd,hh] at h
  omega

def strip (Z : ι → Fin b → γ) (c : Fin b) : Set γ := range (col Z c)

variable [Fintype π] (Q : π → Set γ) (m : π → ℕ)
  {T : ι → Set γ} {Z : ι → Fin b → γ} {c d : Fin b}

def energy (Z : ι → Fin b → γ) := ∑ c, cost b Q m (strip Z c)

structure Best (T : ι → Set γ) (Z : ι → Fin b → γ) : Prop extends Proper T Z where
  least : ∀ Z' : ι → Fin b → γ, Proper T Z' → energy Q m Z ≤ energy Q m Z'

lemma exists_best [Fintype ι] [Fintype γ] (h : Proper T Z) :
    ∃ Z' : ι → Fin b → γ, Best Q m T Z' := by
  let S := Finset.univ.filter (Proper T : (ι → Fin b → γ) → Prop)
  obtain ⟨Z',hZ',hmin⟩ := Finset.exists_min_image S (energy Q m)
    ⟨Z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  exact ⟨Z',(Finset.mem_filter.mp hZ').2,fun Y hY ↦
    hmin Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hY⟩)⟩

variable {Q m} [Fintype γ]

omit [Fintype γ] in
lemma Best.pair (h : Best Q m T Z) (hcd : c ≠ d) {S : Set ι}
    (hs : Proper T (switch Z c d S)) :
    cost b Q m (strip Z c) + cost b Q m (strip Z d) ≤
      cost b Q m (strip (switch Z c d S) c) + cost b Q m (strip (switch Z c d S) d) := by
  refine compare_two (f := fun e ↦ cost b Q m (strip Z e))
    (g := fun e ↦ cost b Q m (strip (switch Z c d S) e))
    hcd ?_ (h.least _ hs)
  intro e hc hd
  simp only [strip,switch_rest hc hd]

lemma Best.points (h : Best Q m T Z) (hcd : c ≠ d) :
    ∃ g : γ → γ, BijOn g (strip Z c \ strip Z d) (strip Z d \ strip Z c) ∧
      ∀ p ∈ strip Z c \ strip Z d,
        point b Q m (strip Z c) p + point b Q m (strip Z d) (g p) ≤
        2 * (point b Q m (strip Z c) (g p) + point b Q m (strip Z d) p) := by
  obtain ⟨g,hg,hs⟩ := h.exchange c d
  refine ⟨g,hg,fun p hp ↦ ?_⟩
  obtain ⟨S,hS,hc,hd⟩ := hs p hp
  have h₁ := h.pair hcd hS
  change strip _ c = insert (g p) (strip _ c \ {p}) at hc
  change strip _ d = insert p (strip _ d \ {g p}) at hd
  rw [hc,hd] at h₁
  have hq : g p ∈ strip Z d \ strip Z c := hg.mapsTo hp
  have h₂ := cost_step b Q m hp.1 hq.2
  have h₃ := cost_step b Q m hq.1 hp.2
  omega

lemma sum_points {b : ℕ} {C D X Y : Set γ} {g : γ → γ} (hg : BijOn g X Y)
    (hs : ∀ p ∈ X, point b Q m C p + point b Q m D (g p) ≤
      2 * (point b Q m C (g p) + point b Q m D p)) :
    load b Q m C X + load b Q m D Y ≤ 2 * (load b Q m C Y + load b Q m D X) := by
  have hh := Finset.sum_le_sum (s := X.toFinset)
    (fun p hp ↦ hs p (mem_toFinset.mp hp))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    sum_map hg (point b Q m D),sum_map hg (point b Q m C)] at hh
  simpa only [point_sum] using hh

lemma Best.load_pair (h : Best Q m T Z) (c d : Fin b) :
    load b Q m (strip Z c) (strip Z c) + load b Q m (strip Z d) (strip Z d) ≤
      2 * (load b Q m (strip Z c) (strip Z d) + load b Q m (strip Z d) (strip Z c)) := by
  by_cases hcd : c = d
  · subst d; omega
  obtain ⟨g,hg,hs⟩ := h.points hcd
  have hh := sum_points hg hs
  have h₁ := load_split b Q m (strip Z c) (strip Z c) (strip Z d)
  have h₂ := load_split b Q m (strip Z c) (strip Z d) (strip Z c)
  have h₃ := load_split b Q m (strip Z d) (strip Z c) (strip Z d)
  have h₄ := load_split b Q m (strip Z d) (strip Z d) (strip Z c)
  rw [inter_comm (strip Z d) (strip Z c)] at h₂ h₄
  omega

end Rota.Full.Balance
