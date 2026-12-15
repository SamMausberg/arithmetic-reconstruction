import Arithmetic.Bases.Exceptional.RotaBlockFrame

/-! Realize a coordinate calculation on the original row vectors. -/
noncomputable section
namespace Rota.Block
open Matrix
open scoped Classical
variable {I J H K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

open Set
variable {P : Type*} [Fintype P] {known : P → Prop} {k : ℕ}

variable {E : Sq I K} {t : ℕ} {D : I → Set I}

def Layout (U : Fin t → Sq I K) (X : P → Sq I K) (w : Fin t → Equiv.Perm I)
    (q : P → Equiv.Perm I) : Prop :=
  ∀ i, LinearIndependent K (Sum.elim (fun a => (U a)ᵀ (w a i)) (fun a => (X a)ᵀ (q a i)))

lemma Mask.arrange (hd : Mask D k) (hc : Fintype.card I = t+k)
    (U : Fin t → Sq I K) (he : E.det ≠ 0) (hu : ∀ a, Copies E (U a)) :
    ∃ w : Fin t → Equiv.Perm I, ∀ i j, j ∉ D i →
      ∃ (a : Fin t) (c : K), c ≠ 0 ∧ (U a)ᵀ (w a i) = c • Eᵀ j := by
  obtain ⟨w,hw⟩ := hd.color hc
  choose p hp using fun a => (hu a).permute he
  refine ⟨fun a => (w a).trans (p a),?_⟩
  intro i j hj
  obtain ⟨a,rfl⟩ := (hw i j).mp hj
  exact ⟨a,hp a _⟩

theorem Test.layout (he : E.det ≠ 0) (hc : Fintype.card I = t + Fintype.card P)
    {U : Fin t → Sq I K} {Y : P → Sq I K} {w : Fin t → Equiv.Perm I} {q : P → Equiv.Perm I}
    (hw : ∀ i j, j ∉ D i → ∃ (a : Fin t) (c : K), c ≠ 0 ∧ (U a)ᵀ (w a i) = c • Eᵀ j)
    (ht : Test D q (fun a => E⁻¹ * Y a)) : Layout U Y w q := by
  intro i
  apply kernel_independent _ (by rw [Fintype.card_sum,Fintype.card_fin,hc])
  intro v hv
  have hzero : Eᵀ.mulVec v = 0 := by
    apply ht i
    · intro j hj
      obtain ⟨a,c,hc',ha⟩ := hw i j hj
      have hz : (U a)ᵀ (w a i) ⬝ᵥ v = 0 := hv (.inl a)
      rw [ha,smul_dotProduct] at hz
      exact (mul_eq_zero.mp hz).resolve_left hc'
    intro a
    rw [normal_eval he]
    exact hv (.inr a)
  exact det_kernel (show Eᵀ.det ≠ 0 from by rwa [Matrix.det_transpose]) (fun j => congrFun hzero j)

theorem Case.realize (h : Case I K known) (he : E.det ≠ 0)
    (hc : Fintype.card I = t + Fintype.card P)
    (U : Fin t → Sq I K) (hu : ∀ a, Copies E (U a))
    (X : P → Sq I K) (hx : ∀ a, (X a).det ≠ 0) :
    ∃ (w : Fin t → Equiv.Perm I) (p : P → Equiv.Perm I),
      ∀ Y : P → Sq I K, (∀ a, (Y a).det ≠ 0) → (∀ a, known a → Y a = X a) →
        ∃ q : P → Equiv.Perm I, (∀ a, known a → q a = p a) ∧ Layout U Y w q := by
  obtain ⟨D,p,hd,hp⟩ := h (fun a => E⁻¹ * X a) (fun a => normal_det he (hx a))
  obtain ⟨w,hw⟩ := hd.arrange hc U he hu
  refine ⟨w,p,?_⟩
  intro Y hy hy'
  obtain ⟨q,hq,ht⟩ := hp (fun a => E⁻¹ * Y a) (fun a => normal_det he (hy a))
    (fun a ha => by simp only [hy' a ha])
  exact ⟨q,hq,ht.layout he hc hw⟩

end Rota.Block
