import Arithmetic.Bases.Layers.DeltaLayerGrow
import Arithmetic.Bases.Arrays.RotaEquitable

/-! Place tokens within each destination group with balanced layer counts. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

variable {α γ ι : Type*} {u : α → γ} {r : γ → ℕ} {s t : γ} {B : ι → Set α}

lemma place [Finite ι] [Finite γ] {E : Type*} [Finite E] (row : E → ι) (v : E → α)
    (hb : ∀ i, BijOn v {e | row e = i} (B i))
    (hr : ∀ i, {e | row e = i}.ncard = r t)
    (hg : ∀ s, {e | u (v e) = s}.ncard = r t * quota r t s)
    (hm : ∀ x, {e | v e = x}.ncard ≤ r t) :
    ∃ A, Local u r t B A := by
  let block := fun e ↦ u (v e)
  let label : E → range v := rangeFactorization v
  letI : Finite (range v) := finite_coe_iff.mpr (finite_range _)
  have he (s : γ) (x : range v) : {e | block e = s ∧ label e = x}.ncard ≤ r t :=
    (ncard_le_ncard (show {e | block e = s ∧ label e = x} ⊆ {e | v e = x.val}
      from fun _ h ↦ congrArg Subtype.val h.2)).trans (hm _)
  obtain ⟨c,hrow,hcol,hi⟩ := Rota.equitable row block label (r t) (quota r t) hr hg he
  have hh (i : ι) (j : Fin (r t)) : ∃ e, row e = i ∧ c e = j := (hrow i).surjOn (mem_univ j)
  choose a ha hc using hh
  have at_row (i : ι) : BijOn (a i) univ {e | row e = i} := by
    refine ⟨fun _ _ ↦ ha _ _,fun j _ k _ h ↦
      (hc i j).symm.trans ((congrArg c h).trans (hc i k)),?_⟩
    intro e he
    exact ⟨c e,mem_univ _,(hrow i).injOn (ha i _) he (hc i _)⟩
  let A := fun i ↦ v ∘ a i
  have hA : Proper B A := by
    refine ⟨fun i ↦ (hb i).comp (at_row i),?_⟩
    intro j i l h
    have hw : a i j = a l j := hi (block (a l j)) (label (a l j))
      ⟨congrArg u h,Subtype.ext h⟩ ⟨rfl,rfl⟩ ((hc i j).trans (hc l j).symm)
    exact (ha i j).symm.trans ((congrArg row hw).trans (ha l j))
  refine ⟨A,hA,?_⟩
  intro j s
  rw [slice_card (hA.col j),← hcol s j]
  apply card (f:=fun i ↦ a i j)
  refine ⟨fun i hi ↦ ⟨hi,hc _ _⟩,fun i _ l _ h ↦
    (ha i j).symm.trans ((congrArg row h).trans (ha l j)),?_⟩
  intro e he
  have h : a (row e) j = e := (hrow (row e)).injOn (ha _ _) rfl ((hc _ _).trans he.2.symm)
  exact ⟨row e,show block (a (row e) j) = s by rw [h]; exact he.1,h⟩

end Rota.Delta.Layer
