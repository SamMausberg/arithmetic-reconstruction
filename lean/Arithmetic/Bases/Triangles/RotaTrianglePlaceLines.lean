import Arithmetic.Bases.Triangles.RotaTrianglePlaceData

/-! Three moving entries in the group table. Each has one fixed coordinate. -/
noncomputable section
namespace Rota.Triangle
open Set
open scoped Classical
variable {G α τ : Type*}
namespace Positive.Place

variable [Group G]

def moving (i : Fin 3) (r c : G) (b : Fin 3) (z : G) : Tri G :=
  triple i (ref (i+2) (third z r) (third r c)) (ref i z r) (ref (i+2) c z) b

@[simp] lemma extra (i : Fin 3) (r c z : G) :
    moving i r c i z = ref (i+2) (third z r) (third r c) := triple_fst ..
@[simp] lemma left (i : Fin 3) (r c z : G) :
    moving i r c (i+1) z = ref i z r := triple_snd ..
@[simp] lemma right (i : Fin 3) (r c z : G) :
    moving i r c (i+2) z = ref (i+2) c z := triple_third ..

@[simp] lemma ref20 (i : Fin 3) (x y : G) : ref (i+2) x y i = y := by
  simpa only [dec_inc] using ref_snd (i+2) x y
@[simp] lemma ref21 (i : Fin 3) (x y : G) : ref (i+2) x y (i+1) = third x y := by
  simpa only [dec_dec] using ref_third (i+2) x y
@[simp] lemma ref12 (i : Fin 3) (x y : G) : ref (i+1) x y (i+2) = y := by
  simpa only [inc_inc] using ref_snd (i+1) x y
@[simp] lemma ref10 (i : Fin 3) (x y : G) : ref (i+1) x y i = third x y := by
  simpa only [inc_dec] using ref_third (i+1) x y

lemma fixed_line (i : Fin 3) (r c : G) (b : Fin 3) (z : G) :
    moving i r c b z b = ref (i+1) r c b := by
  rcases cases3 i b with rfl|rfl|rfl <;> simp

@[simp] lemma third_inj₁ {x x' y : G} : third x y = third x' y ↔ x = x' := by simp [third]
@[simp] lemma third_inj₂ {x y y' : G} : third x y = third x y' ↔ y = y' := by simp [third]

lemma moving_inj (i : Fin 3) (r c : G) (b j : Fin 3) (hj : j ≠ b) :
    Function.Injective (fun z => moving i r c b z j) := by
  intro x y h
  rcases cases3 i b with hb|hb|hb <;> subst b <;>
    rcases cases3 i j with hj'|hj'|hj' <;> subst j <;>
    first | exact (hj rfl).elim | simpa using h

lemma line_inj (i : Fin 3) (r c : G) (b : Fin 3) : Function.Injective (moving i r c b) := by
  intro x y h
  have hb : b+1 ≠ b := (show ∀ k : Fin 3, k+1 ≠ k by decide) b
  exact moving_inj i r c b (b+1) hb (congrFun h _)

variable [Fintype G] [Fintype τ]
variable {H : Positive α τ} {S : Set α} {f : α → G} {R : τ → Set (Tri G)}
    {κ : τ → Fin 3} {P₀ : Set (Tri G)} {K : ℕ}

def Clear (H : Positive α τ) (S : Set α) (f : α → G) (R : τ → Set (Tri G))
    (P₀ : Set (Tri G)) (K : ℕ) (i : Fin 3) (r c : G) (b : Fin 3) (z : G) : Prop :=
  moving i r c b z ∉ covered R P₀ ∧
    ∀ j, j ≠ b → moving i r c b z j ∉ heavy H S f R K j

lemma Good.line_cost (h : Good H S f R κ P₀ K) (hs : H.Small K) (lo : 100 ≤ K)
    (old : ∀ i x, {p ∈ P₀ | p i = x}.ncard ≤ K) (i : Fin 3) (r c : G) (b : Fin 3) :
    Cost (Clear H S f R P₀ K i r c b) (12*K + 3*K) := by
  have hc : Cost (fun z => moving i r c b z ∉ covered R P₀) (12*K) :=
    (cost_avoid _ (line_inj i r c b) (h.line_bound lo old b (ref (i+1) r c b))).mono
      le_rfl (fun z hz hm => hz ⟨hm,fixed_line ..⟩)
  refine hc.both (cost_three (P := fun j z => j ≠ b →
      moving i r c b z j ∉ heavy H S f R K j) (fun j => ?_))
  exact cost_of_when _ _ (fun hj => cost_avoid _ (moving_inj i r c b j hj)
    (h.heavy_bound hs lo j))

end Positive.Place
end Rota.Triangle
