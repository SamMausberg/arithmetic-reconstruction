import Arithmetic.Bases.Triangles.RotaTrianglePlaceStep

/-! No collisions of reference triangles. -/
noncomputable section
namespace Rota.Triangle
open Set
open scoped Classical
variable {G α τ : Type*}
namespace Positive.Place
variable [Group G]
variable {H : Positive α τ} {a : α} {S : Set α} {f : α → G}
    {R : τ → Set (Tri G)} {κ : τ → Fin 3} {P₀ : Set (Tri G)} {K : ℕ} {z : G}

local notation "ι₀" => H.color a
local notation "r₀" => (fun (t : τ) => f (H.edge t (H.color a+1)))
local notation "c₀" => (fun (t : τ) => f (H.edge t (H.color a+2)))

local notation "Δ₀" => (fun (t : τ) => more (H.color a) (r₀ t) (c₀ t) z
  (H.edge t (H.color a+1) ∈ S) (H.edge t (H.color a+2) ∈ S))
local notation "R₁" => reserve H S f R a z
variable {t u : τ} {p : Tri G}

lemma Good.base_mem (h : Good H S f R κ P₀ K) (hr : H.edge t (ι₀+1) ∈ S)
    (hc : H.edge t (ι₀+2) ∈ S) : ref (ι₀+1) (r₀ t) (c₀ t) ∈ R t := by
  simpa only [inc_inc] using h.pair t (ι₀+1) hr (by rwa [inc_inc])

lemma Good.old_new (h : Good H S f R κ P₀ K) (hp : p ∈ R₁ t) :
    p ∈ R t ∨ (t ∈ H.incident a ∧ p ∈ Δ₀ t) := by
  unfold reserve at hp
  split at hp
  · next ht =>
      rcases hp with ⟨hr,hc,rfl⟩ | hn
      · exact Or.inl (h.base_mem hr hc)
      exact Or.inr ⟨ht,hn⟩
  exact Or.inl hp

lemma Good.resolve (h : Good H S f R κ P₀ K) (hp : p ∈ Δ₀ t) :
    ∃ b, p = moving ι₀ (r₀ t) (c₀ t) b z ∧ touch H S f R t b (p b) := by
  rcases hp with ⟨hr,rfl⟩|⟨hc,rfl⟩|⟨hr,hc,rfl⟩
  · exact ⟨ι₀+1,(left ..).symm,Or.inl ⟨hr,(ref_snd ..).symm⟩⟩
  · exact ⟨ι₀+2,(right ..).symm,Or.inl ⟨hc,(ref_fst ..).symm⟩⟩
  exact ⟨ι₀,(extra ..).symm,Or.inr ⟨_,h.base_mem hr hc,by simp⟩⟩

lemma Good.clear_new (h : Good H S f R κ P₀ K) (hz : Fresh H S f R P₀ K a z)
    (ht : t ∈ H.incident a) (hp : p ∈ Δ₀ t) : p ∉ covered R P₀ := by
  obtain ⟨b,rfl,_⟩ := h.resolve hp
  exact (hz.clear _ ht b).1

lemma lr {i : Fin 3} {r c : G} (he : ref i z r = ref (i+2) c z) :
    z = third r c := by
  have hm : third z r = c := by simpa using congrFun he (i+2)
  rw [← hm,third_left]

lemma Good.coincide (h : Good H S f R κ P₀ K) (hz : Fresh H S f R P₀ K a z)
    (ht : t ∈ H.incident a) (hu : u ∈ H.incident a) (hp : p ∈ Δ₀ t) (hq : p ∈ Δ₀ u) :
    t = u := by
  have common : H.edge t ι₀ = H.edge u ι₀ := (show H.edge t ι₀ = a from ht).trans
    (show H.edge u ι₀ = a from hu).symm
  have hr := h.sep t u ι₀ (ι₀+1) ((show ∀ i : Fin 3, i ≠ i+1 by decide) ι₀) common
  have hc := h.sep t u ι₀ (ι₀+2) ((show ∀ i : Fin 3, i ≠ i+2 by decide) ι₀) common
  rcases hp with ⟨hrt,rfl⟩|⟨hct,rfl⟩|⟨hrt,_,rfl⟩ <;>
    rcases hq with ⟨hru,e⟩|⟨hcu,e⟩|⟨hru,_,e⟩
  · exact hr hrt hru (by simpa using congrFun e (ι₀+1))
  · exact (hz.cross _ ht _ hu (lr e)).elim
  · exact (hz.cross _ hu _ hu (by simpa using congrFun e ι₀)).elim
  · exact (hz.cross _ hu _ ht (lr e.symm)).elim
  · exact hc hct hcu (by simpa using congrFun e (ι₀+2))
  · exact (hz.cross _ hu _ hu (by simpa using congrFun e ι₀)).elim
  · exact (hz.cross _ ht _ ht (by simpa using congrFun e.symm ι₀)).elim
  · exact (hz.cross _ ht _ ht (by simpa using congrFun e.symm ι₀)).elim
  exact hr hrt hru (by simpa using congrFun e (ι₀+2))

lemma Good.update_safe (h : Good H S f R κ P₀ K) (hz : Fresh H S f R P₀ K a z) (t : τ) :
    Disjoint (R₁ t) P₀ := by
  refine Set.disjoint_left.mpr ?_
  intro p hp h₀
  rcases h.old_new hp with hold|⟨ht,hn⟩
  · exact disjoint_left.mp (h.safe _) hold h₀
  exact h.clear_new hz ht hn (Or.inl h₀)

lemma Good.update_apart (h : Good H S f R κ P₀ K) (hz : Fresh H S f R P₀ K a z) :
    Pairwise fun t u => Disjoint (R₁ t) (R₁ u) := by
  intro t u hne
  refine disjoint_left.mpr ?_
  intro p hp hq
  rcases h.old_new hp with h1|⟨ht,h1⟩ <;> rcases h.old_new hq with h2|⟨hu,h2⟩
  · exact disjoint_left.mp (h.apart hne) h1 h2
  · exact h.clear_new hz hu h2 (Or.inr (mem_iUnion.mpr ⟨_,h1⟩))
  · exact h.clear_new hz ht h1 (Or.inr (mem_iUnion.mpr ⟨_,h2⟩))
  exact hne (h.coincide hz ht hu h1 h2)

end Positive.Place
end Rota.Triangle
