import Arithmetic.Bases.FinalRow.RotaSevenProjection

/-! Every pair of frames in dimension seven admits a three-coordinate
test with independent normals and usable complements. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

variable {X Y : Big K}

theorem usable (hx : X.det ≠ 0) (hy : Y.det ≠ 0) :
    ∃ (e f g : Order) (p q : Perm),
      (last X e f).det ≠ 0 ∧ (last Y e g).det ≠ 0 ∧
      (normals (first X e f)ᵀ (first Y e g)ᵀ p q).det ≠ 0 := by
  by_contra! hn
  apply DualFamily.impossible (family X hx) (family Y hy)
  intro i j k hij hik hjk
  obtain ⟨e,he⟩ := order_of hij hik hjk
  let U := slice X e hx
  let V := slice Y e hy
  have h : U.Stuck V := by
    intro s t hs ht p q
    obtain ⟨f,rfl⟩ := extend (ready_inj X e hx hs)
    obtain ⟨g,rfl⟩ := extend (ready_inj Y e hy ht)
    exact hn e f g p q ((slice_ready X e f hx).mp hs) ((slice_ready Y e g hy).mp ht)
  obtain ⟨s,hs⟩ := slice_basis X e hx
  obtain ⟨t,ht⟩ := slice_basis Y e hy
  exact ⟨_,_,hs.2,ht.2,h s t hs.1 ht.1,
    frame X e hx he _ (U.paired V h hs ht),frame Y e hy he _ (V.paired U (h.flip U V) ht hs)⟩

end Rota.Seven
