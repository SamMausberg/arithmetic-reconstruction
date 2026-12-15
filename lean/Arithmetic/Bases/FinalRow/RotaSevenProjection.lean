import Arithmetic.Bases.FinalRow.RotaSevenMinor
import Arithmetic.Bases.FinalRow.RotaSevenFamily

/-! Restriction of an invertible matrix and its inverse to three marked
coordinates. A label triple is ready exactly when the other four columns
are independent on the other four coordinates. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

variable (X : Big K) (e f : Order) {a i j k : Idx}

def col (a : Idx) : Ray K := ⟨Xᵀ a, (X⁻¹) a⟩

def family (hx : X.det ≠ 0) : DualFamily K where
  v := col X
  covers i := by
    have he : (X * X⁻¹) i i ≠ 0 := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx),Matrix.one_apply_eq]
      exact one_ne_zero
    rw [Matrix.mul_apply] at he
    obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    exact ⟨a,left_ne_zero_of_mul ha,right_ne_zero_of_mul ha⟩
  trace a := by
    change (X⁻¹ * X) a a ≠ 0
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx),Matrix.one_apply_eq]
    exact one_ne_zero
  off a b hn := by
    change (X⁻¹ * X) a b = 0
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx),Matrix.one_apply_ne hn]

def subX (a : Idx) : Vec K := fun i => X (pick e i) a
def subU (a : Idx) : Vec K := fun i => X⁻¹ a (pick e i)

lemma pick_inj : Function.Injective (pick e) := e.injective.comp Sum.inl_injective

def slice (hx : X.det ≠ 0) : Slice K where
  x := subX X e
  u := subU X e
  total z := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,subX,subU,dotProduct]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have he (j : Tri) :
        (∑ a, X⁻¹ a (pick e j) * z j * X (pick e i) a) = if i = j then z j else 0 := by
      calc
        _ = (X * X⁻¹) (pick e i) (pick e j) * z j := by
          rw [Matrix.mul_apply,Finset.sum_mul]
          exact Finset.sum_congr rfl (fun a _ => by ring)
        _ = _ := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx),Matrix.one_apply]
          simp only [(pick_inj e).eq_iff,ite_mul,one_mul,zero_mul]
    simp_rw [he]
    simp

lemma slice_ready (hx : X.det ≠ 0) :
    (slice X e hx).ready (pick f) ↔ (last X e f).det ≠ 0 :=
  complement hx e f

lemma slice_basis (hx : X.det ≠ 0) : ∃ s, (slice X e hx).basis s := by
  obtain ⟨p,hp,hq⟩ := initial X hx e
  refine ⟨pick p,(slice_ready X e p hx).mpr hq,?_⟩
  change (first X e p)ᵀ.det ≠ 0
  rwa [det_transpose]

lemma ready_inj (hx : X.det ≠ 0) {s : Tri → Idx} (hs : (slice X e hx).ready s) :
    Function.Injective s := by
  intro i j he
  by_contra hn
  apply hs
  apply Matrix.det_zero_of_row_eq hn
  change subU X e (s i) = subU X e (s j)
  rw [he]

lemma order_of (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ p : Order, pick p = ![i,j,k] := by
  apply extend
  intro a b
  fin_cases a <;> fin_cases b <;> simp [hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]

theorem frame (hx : X.det ≠ 0) (he : pick e = ![i,j,k])
    (A : Mat K) (h : ∀ a, subX X e a ≠ 0 → subU X e a ≠ 0 →
      Member A (subX X e a) (subU X e a)) : HasFrame (family X hx).v A i j k := by
  intro a ha
  have ex : subX X e a = (col X a).xs i j k := by
    funext r
    unfold subX
    rw [he]
    fin_cases r <;> rfl
  have eu : subU X e a = (col X a).us i j k := by
    funext r
    unfold subU
    rw [he]
    fin_cases r <;> rfl
  have hl := (col X a).live_vectors (i := i) (j := j) (k := k) ha
  have hb := h a (ex.trans_ne hl.1) (eu.trans_ne hl.2)
  rwa [ex,eu] at hb

end Rota.Seven
