import Arithmetic.Bases.Triangles.RotaTrianglePlaceCollide

/-! Preserving the incidence and separation conditions. -/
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

lemma hit_at {j : Fin 3} (he : H.edge t j = a) :
    j = ι₀ ∧ t ∈ H.incident a := by
  have hj := H.proper t j
  rw [he] at hj
  exact ⟨hj.symm,show H.edge t ι₀ = a by rw [hj,he]⟩

lemma Fresh.ne {i j : Fin 3} (hz : Fresh H S f R P₀ K a z)
    (he : H.edge t j = a) (hi : H.edge t i = H.edge u i) :
    z ≠ f (H.edge u j) := by
  obtain ⟨rfl',ht⟩ := hit_at he
  rw [rfl']
  apply hz.new t ht i u
  show H.edge u (H.color (H.edge t i)) = H.edge t i
  rw [H.proper,hi]

lemma Good.update_sep (h : Good H S f R κ P₀ K) (hz : Fresh H S f R P₀ K a z) :
    Separated H (insert a S) (put f a z) := by
  intro t u i j hij hi ht hu eq
  by_cases et : H.edge t j = a <;> by_cases eu : H.edge u j = a
  · exact H.linear t u i j hij hi (et.trans eu.symm)
  · rw [put,if_pos et,put,if_neg eu] at eq
    exact (hz.ne et hi eq).elim
  · rw [put,if_neg et,put,if_pos eu] at eq
    exact (hz.ne eu hi.symm eq.symm).elim
  rw [put,if_neg et,put,if_neg eu] at eq
  exact h.sep t u i j hij hi ((mem_insert_iff.mp ht).resolve_left et)
    ((mem_insert_iff.mp hu).resolve_left eu) eq

lemma Good.touch_step (h : Good H S f R κ P₀ K) (hz : Fresh H S f R P₀ K a z)
    {i : Fin 3} {x : G} (hp : touch H (insert a S) (put f a z) R₁ t i x) :
    touch H S f R t i x ∨ t ∈ H.incident a ∧ x ∉ heavy H S f R K i := by
  rcases hp with ⟨hv,rfl⟩ | ⟨p,hp,rfl⟩
  · by_cases he : H.edge t i = a
    · obtain ⟨e,ht⟩ := hit_at he
      rw [put,if_pos he]
      exact Or.inr ⟨ht,by rw [e]; exact hz.light⟩
    exact Or.inl (Or.inl ⟨(mem_insert_iff.mp hv).resolve_left he,(if_neg he).symm⟩)
  rcases h.old_new hp with hold|⟨ht,hm⟩
  · exact Or.inl (Or.inr ⟨p,hold,rfl⟩)
  obtain ⟨b,e,hb⟩ := h.resolve hm
  by_cases eb : i = b
  · exact Or.inl (by rwa [eb])
  exact Or.inr ⟨ht,by rw [e]; exact (hz.clear t ht b).2 _ eb⟩

variable [Fintype τ]

lemma Good.update_cap (h : Good H S f R κ P₀ K) (hz : Fresh H S f R P₀ K a z)
    (ha : (H.incident a).ncard ≤ 4) (i : Fin 3) (x : G) :
    load H (insert a S) (put f a z) R₁ i x ≤ 2*K+4 := by
  by_cases heavyx : x ∈ heavy H S f R K i
  · refine le_trans ?_ (h.cap i x)
    exact ncard_le_ncard fun _ hp =>
      (h.touch_step hz hp).resolve_right (fun him => him.2 heavyx)
  have hlt : load H S f R i x ≤ 2*K := le_of_not_ge (fun h => heavyx h)
  refine le_trans ?_ ((ncard_union_le _ _).trans (Nat.add_le_add hlt ha))
  exact ncard_le_ncard fun _ hp => (h.touch_step hz hp).imp_right And.left

variable [Fintype G]

lemma Good.extend (h : Good H S f R κ P₀ K) (hz : Fresh H S f R P₀ K a z)
    (ha : (H.incident a).ncard ≤ 4) :
    Good H (insert a S) (put f a z) R₁ (turn H κ a) P₀ K :=
  ⟨h.update_sep hz,h.update_small a z,h.update_cap hz ha,h.update_safe hz,h.update_apart hz,
   h.update_pair z,h.update_full hz⟩

end Positive.Place
end Rota.Triangle
