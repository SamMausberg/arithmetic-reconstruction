import Arithmetic.Rank.Machines.RankUniversalScalars
import Mathlib.RingTheory.Jacobson.Ring

/-!
Rank upper bounds descend along arbitrary field extensions after allowing
an increase in block size. A low-rank factorization is preserved in a
residue field of a finitely generated algebra, and Zariski's lemma makes
the residue field finite dimensional. This avoids any effectiveness
assumption about the original field.
-/
namespace NCPoly
open Module LinearMap
noncomputable section

variable {ι σ τ β R S K E : Type*}

theorem rank_factors [Field K] [Fintype σ] [Fintype τ] (M : Matrix σ τ K) :
    ∃ (A : Matrix σ (Fin M.rank) K) (B : Matrix (Fin M.rank) τ K), M = A * B := by
  classical
  let L := M.mulVecLin
  let P := LinearMap.range L
  have he : finrank K P = finrank K (Fin M.rank → K) := by
    rw [finrank_pi,Fintype.card_fin]
    rfl
  let e := LinearEquiv.ofFinrankEq _ _ he
  let A := P.subtype.comp e.symm.toLinearMap
  let B := e.toLinearMap.comp L.rangeRestrict
  have hl : A.comp B = L := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (L.rangeRestrict x))).val = L x
    rw [e.symm_apply_apply]
    rfl
  refine ⟨LinearMap.toMatrix' A,LinearMap.toMatrix' B,?_⟩
  rw [← LinearMap.toMatrix'_comp,hl]
  exact (LinearMap.toMatrix'_toLin' M).symm

theorem rank_of_factor [Field K] [Fintype τ] {r : ℕ} {M : Matrix σ τ K}
    {A : Matrix σ (Fin r) K} {B : Matrix (Fin r) τ K} (h : M = A * B) : M.rank ≤ r := by
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans
    (A.rank_le_card_width.trans_eq (Fintype.card_fin _))

variable [Fintype β] [DecidableEq β]

def form [CommRing R] (F : Matrix σ τ (Expr ι)) (X : ι → Matrix β β R) :
    Matrix (σ × β) (τ × β) R :=
  Matrix.of fun i j => eval X (F i.1 j.1) i.2 j.2

theorem form_map [CommRing R] [CommRing S] (f : R →+* S)
    (F : Matrix σ τ (Expr ι)) (X : ι → Matrix β β R) :
    (form F X).map f = form F (f.mapMatrix ∘ X) := by
  ext i j
  exact congrArg (fun A : Matrix β β S => A i.2 j.2) (map_eval f.mapMatrix X (F i.1 j.1))

variable [Field K] [Field E] [Fintype σ] [Fintype τ] (F : Matrix σ τ (Expr ι))

theorem rank_mapped_le (f : K →+* E) (X : ι → Matrix β β K) :
    NCPoly.rank F (f.mapMatrix ∘ X) ≤ NCPoly.rank F X := by
  obtain ⟨A,B,h⟩ := rank_factors (form F X)
  have he := congrArg (fun M => Matrix.map M f) h
  simp only [form_map,Matrix.map_mul] at he
  exact rank_of_factor he

theorem extension_upper (f : K →+* E) {v : ℝ} (h : v ∈ NCPoly.costs K F) :
    ∃ w ∈ NCPoly.costs E F, w ≤ v := by
  obtain ⟨n,hn,X,rfl⟩ := h
  refine ⟨_,⟨n,hn,f.mapMatrix ∘ X,rfl⟩,?_⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (rank_mapped_le F f X)) (by positivity)

variable [Fintype ι] [Algebra K E]

theorem factor_descent (K : Type*) [Field K] [Algebra K E] {n r : ℕ}
    (hn : 0 < n) (X : ι → Matrix (Fin n) (Fin n) E)
    (A : Matrix (σ × Fin n) (Fin r) E) (B : Matrix (Fin r) (τ × Fin n) E)
    (h : form F X = A * B) :
    ∃ w ∈ NCPoly.costs K F, w ≤ (r:ℝ)/n := by
  let J := (ι × Fin n × Fin n) ⊕ ((σ × Fin n) × Fin r) ⊕ (Fin r × (τ × Fin n))
  let f : J → E := Sum.elim (fun t => X t.1 t.2.1 t.2.2)
    (Sum.elim (fun t => A t.1 t.2) (fun t => B t.1 t.2))
  let D := Algebra.adjoin K (Set.range f)
  letI : Algebra.FiniteType K D := Algebra.FiniteType.adjoin_of_finite (Set.finite_range f)
  let g : J → D := fun t => ⟨f t,Algebra.subset_adjoin (Set.mem_range_self t)⟩
  let X' : ι → Matrix (Fin n) (Fin n) D := fun c => Matrix.of (fun i j => g (.inl (c,i,j)))
  let A' : Matrix (σ × Fin n) (Fin r) D := Matrix.of fun i j => g (.inr (.inl (i,j)))
  let B' : Matrix (Fin r) (τ × Fin n) D := Matrix.of fun i j => g (.inr (.inr (i,j)))
  have hd : form F X' = A' * B' := by
    let φ := D.val.toRingHom
    have hi : Function.Injective φ := Subtype.val_injective
    apply Matrix.map_injective hi
    simp only [form_map,Matrix.map_mul]
    exact h
  obtain ⟨I,hI⟩ := Ideal.exists_maximal D
  letI := Ideal.Quotient.field I
  letI : FiniteDimensional K (D ⧸ I) := finite_of_finite_type_of_isJacobsonRing K (D ⧸ I)
  let φ := Ideal.Quotient.mk I
  let X'' := φ.mapMatrix ∘ X'
  have he := congrArg (fun M => Matrix.map M φ) hd
  simp only [form_map,Matrix.map_mul] at he
  have hr : NCPoly.rank F X'' ≤ r := rank_of_factor he
  refine ⟨_,finite_extension_costs K (D ⧸ I) F ⟨n,hn,X'',rfl⟩,?_⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity)

theorem extension_lower (K : Type*) [Field K] [Algebra K E] {v : ℝ}
    (h : v ∈ NCPoly.costs E F) : ∃ w ∈ NCPoly.costs K F, w ≤ v := by
  obtain ⟨n,hn,X,rfl⟩ := h
  obtain ⟨A,B,h⟩ := rank_factors (form F X)
  exact factor_descent F K hn X A B h

theorem least_extension (K E : Type*) [Field K] [Field E] [Algebra K E] (v : ℝ) :
    IsLeast (NCPoly.costs K F) v ↔ IsLeast (NCPoly.costs E F) v := by
  have h₁ : v ∈ lowerBounds (NCPoly.costs K F) ↔ v ∈ lowerBounds (NCPoly.costs E F) := by
    constructor
    · intro h x hx
      obtain ⟨y,hy,hle⟩ := extension_lower F K hx
      exact (h hy).trans hle
    · intro h x hx
      obtain ⟨y,hy,hle⟩ := extension_upper F (algebraMap K E) hx
      exact (h hy).trans hle
  constructor
  · intro h
    obtain ⟨w,hw,hle⟩ := extension_upper F (algebraMap K E) h.1
    have hl := h₁.mp h.2
    exact ⟨(le_antisymm (hl hw) hle).symm ▸ hw,hl⟩
  · intro h
    obtain ⟨w,hw,hle⟩ := extension_lower F K h.1
    have hl := h₁.mpr h.2
    exact ⟨(le_antisymm (hl hw) hle).symm ▸ hw,hl⟩

end
end NCPoly
