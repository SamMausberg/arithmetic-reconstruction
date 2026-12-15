import Arithmetic.Arrangements.Triples.TripleBasis

/-!
Coordinate factorizations use two linear maps between V and K^c. Each
label has its own subset of coordinates. The decoding map takes their
spans to an intermediate triple of defect at most c - dim V.
-/
noncomputable section
namespace TripleDefect
open Module Submodule

variable {K V W ι : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The vectors supported on s. -/
def axes (K : Type) [Field K] (s : Set ι) : Submodule K (ι → K) where
  carrier := {v | ∀ i, i ∉ s → v i = 0}
  zero_mem' := by intro _ _; rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro r x hx i hi
    rw [Pi.smul_apply,hx i hi,smul_zero]

def axial (K : Type) [Field K] (s t u : Set ι) : Triple K (ι → K) :=
  ⟨axes K s,axes K t,axes K u⟩

theorem axial_kills (s t u : Set ι) : Kills (axial K s t u) (axial K s t u) := by
  classical
  intro x hx
  obtain ⟨y,hy,z,hz,h⟩ := mem_sup.mp hx.2
  let v : ι → K := fun i => if i ∈ t then x i else 0
  have va : v ∈ axes K s := by
    intro i hi
    simp [v,hx.1 i hi]
  have vb : v ∈ axes K t := by intro i hi; simp [v,hi]
  have wc : x - v ∈ axes K u := by
    intro i hi
    by_cases hit : i ∈ t
    · simp [v,hit]
    · have h0 : x i = 0 := by rw [←h,Pi.add_apply,hy i hit,hz i hi,add_zero]
      simp [v,hit,h0]
  exact mem_sup.mpr ⟨v,⟨va,vb⟩,x-v,⟨(axes K s).sub_mem hx.1 va,wc⟩,add_sub_cancel _ _⟩

def Adapts {n : ℕ} (e : V ≃ₗ[K] (Fin n → K)) (A : Submodule K V) :=
  ∃ s : Set (Fin n), ∀ x, x ∈ A ↔ e x ∈ axes K s

theorem adapts_of_span {n : ℕ} (b : Basis (Fin n) K V) (S : Set V)
    (h : S ⊆ Set.range b) : Adapts b.equivFun (span K S) := by
  let s := b ⁻¹' S
  have eq : b '' s = S := Set.image_preimage_eq_of_subset h
  refine ⟨s,fun x => ?_⟩
  rw [← eq,b.mem_span_image,Basis.equivFun_apply]
  constructor
  · intro hx i hi
    by_contra hn
    exact hi (hx (Finsupp.mem_support_iff.mpr hn))
  · intro hx i hi
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hi) (hx i hn)

theorem simultaneous [FiniteDimensional K V] (Y : Triple K V) (h : Kills Y Y) :
    ∃ e : V ≃ₗ[K] (Fin (finrank K V) → K),
      Adapts e Y.A ∧ Adapts e Y.B ∧ Adapts e Y.C := by
  classical
  obtain ⟨s,hs,cs,⟨a,ha,ea⟩,⟨b,hb,eb⟩,⟨c,hc,ec⟩⟩ := simultaneous_set Y h
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans cs)
  let v : Fin (finrank K V) → V := fun i => (e.symm i).val
  have vr : Set.range v = (s : Set V) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property
    · intro hx
      exact ⟨e ⟨x,hx⟩,by simp [v]⟩
  have hv : ⊤ ≤ span K (Set.range v) := by rw [vr,hs]
  let B := basisOfTopLeSpanOfCardEqFinrank v hv (Fintype.card_fin _)
  have br : Set.range B = (s : Set V) := by
    rw [show ⇑B = v from coe_basisOfTopLeSpanOfCardEqFinrank v hv _,vr]
  refine ⟨B.equivFun,?_,?_,?_⟩
  · rw [←ea]
    exact adapts_of_span B _ (by rw [br]; exact ha)
  · rw [←eb]
    exact adapts_of_span B _ (by rw [br]; exact hb)
  · rw [←ec]
    exact adapts_of_span B _ (by rw [br]; exact hc)

/-- The interval problem at a specified number of coordinates. -/
def Realizes (L U : Triple K V) (c : ℕ) :=
  ∃ (P : V →ₗ[K] (Fin c → K)) (Q : (Fin c → K) →ₗ[K] V) (s t u : Set (Fin c)),
    Function.LeftInverse Q P ∧ Below (image P L) (axial K s t u) ∧
    Below (image Q (axial K s t u)) U

variable {L U : Triple K V} {c : ℕ}

theorem num_image (P : V →ₗ[K] W) (L : Triple K V) :
    (num L).map P ≤ num (image P L) := by
  unfold num image
  exact (map_inf_le P).trans (by rw [Submodule.map_sup])

theorem den_image (Q : W →ₗ[K] V) (Y : Triple K W) :
    (den Y).map Q ≤ den (image Q Y) := by
  unfold den image
  rw [Submodule.map_sup]
  exact sup_le_sup (map_inf_le Q) (map_inf_le Q)

theorem section_below {Y : Triple K W} {P : V →ₗ[K] W} {Q : W →ₗ[K] V}
    (h : Function.LeftInverse Q P) (hp : Below (image P L) Y) :
    Below L (image Q Y) := by
  have step (A : Submodule K V) (B : Submodule K W) (a : A.map P ≤ B) : A ≤ B.map Q := by
    intro x hx
    exact ⟨P x,a ⟨x,hx,rfl⟩,h x⟩
  exact ⟨step _ _ hp.a,step _ _ hp.b,step _ _ hp.c⟩

theorem kills_of_realizes (r : Realizes L U c) : Kills L U := by
  obtain ⟨P,Q,s,t,u,h,hp,hq⟩ := r
  intro x hx
  have py := num_mono hp (num_image P L ⟨x,hx,rfl⟩)
  exact den_mono hq (den_image Q _ ⟨P x,axial_kills s t u py,h x⟩)

theorem lower [FiniteDimensional K V] (r : Realizes L U c) :
    ∃ Y, Between L U Y ∧ finrank K V + defect Y ≤ c := by
  obtain ⟨P,Q,s,t,u,h,hp,hq⟩ := r
  refine ⟨image Q (axial K s t u),⟨section_below h hp,hq⟩,?_⟩
  have hb := image_bound Q (axial_kills s t u)
  have eq := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h.surjective,finrank_top,finrank_pi,Fintype.card_fin] at eq
  omega

end TripleDefect
