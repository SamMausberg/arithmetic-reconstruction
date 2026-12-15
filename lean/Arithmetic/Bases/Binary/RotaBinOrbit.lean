import Arithmetic.Bases.Binary.RotaBinInverse
import Arithmetic.Bases.Binary.RotaBinCounts

/-!
# Bounding and separating binary coordinate orbits

A matrix has 120² relabellings. Its columns are distinct, so a row
permutation determines the column permutation in any fixed fibre.
The packed weight comparisons certify an upper bound for this fibre
and distinguish the representatives.
-/

open Matrix Function
open scoped Classical
noncomputable section
namespace Rota.Field5.Binary.Orbit

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

abbrev G := Perm × Perm
def relabel (A : Mat K) (p : G) : Mat K := A.submatrix p.1 p.2
def orbit (z : Idx → ℕ) : Finset (Mat K) := Finset.univ.image (relabel (decode z))

variable {A B : Mat K} {z w : Idx → ℕ} {p q : G}

lemma row_ne (h : A.det ≠ 0) (r : Perm) : (A.submatrix r id).det ≠ 0 := by
  intro h'
  have he : (A.submatrix r id).submatrix r.symm id = A := by ext; simp
  have eq := Matrix.det_permute r.symm (A.submatrix r id)
  rw [he,h',mul_zero] at eq
  exact h eq

lemma relabel_ne (h : A.det ≠ 0) (r : G) : (relabel A r).det ≠ 0 := by
  intro h'
  have he : (relabel A r).submatrix id r.2.symm = A.submatrix r.1 id := by
    ext; simp [relabel]
  have eq := Matrix.det_permute' r.2.symm (relabel A r)
  rw [he,h',mul_zero] at eq
  exact row_ne h _ eq

lemma undo (he : relabel A p = relabel B q) :
    A = relabel B (p.1.symm.trans q.1,p.2.symm.trans q.2) := by
  ext i j
  have hh := congrArg (fun C ↦ C (p.1.symm i) (p.2.symm j)) he
  simpa [relabel] using hh

lemma key_sum (z : Idx → ℕ) : key z = ∑ i, spot (z i) := by
  simp [key,Fin.sum_univ_succ,add_assoc]

lemma id_convert {x : ℕ} (hx : x < 32) : convert id x = x := by
  have h : ∀ y : Fin 32, convert id y.val = y.val := by decide +kernel
  exact h ⟨x,hx⟩

set_option maxRecDepth 5000

lemma key_relabel (hz : z ∈ reps) (he : decode z = relabel (decode w) p) :
    key z = weights w p.1 := by
  have hc (j : Idx) : z j = convert p.1 (w (p.2 j)) := by
    rw [← id_convert (digits hz j),convert,convert]
    congr 1
    funext i
    have h := congrArg (fun C ↦ C i j) he
    simp only [decode,relabel,of_apply,submatrix_apply] at h
    simp only [id_eq]
    cases h₁ : (z j).testBit i.val <;> cases h₂ : (w (p.2 j)).testBit (p.1 i).val <;>
      simp_all only [Bool.false_eq_true,if_false,if_true,one_ne_zero,zero_ne_one]
  rw [key_sum,weights,key_sum]
  simp_rw [hc]
  exact Equiv.sum_comp p.2 (fun i ↦ spot (convert p.1 (w i)))

lemma same_rep (hz : z ∈ reps) (hw : w ∈ reps) (he : relabel (decode z) p = relabel (decode w) q) :
    z = w := by
  refine num_inj hz hw (le_antisymm ?_ ?_)
  · rw [key_relabel hz (undo he)]
    exact maximal hw _ (mem_permList _)
  · rw [key_relabel hw (undo he.symm)]
    exact maximal hz _ (mem_permList _)

lemma fibre_inj (ha : A.det ≠ 0) (he : relabel A p = relabel A q)
    (hr : p.1 = q.1) : p = q := by
  refine Prod.ext hr (Equiv.ext fun j ↦ ?_)
  by_contra hn
  apply ha
  apply Matrix.det_zero_of_column_eq hn
  intro k
  have h := congrArg (fun C ↦ C (q.1.symm k) j) he
  simpa [relabel,hr] using h

lemma fibre_card (hz : z ∈ reps) (p : G) :
    (Finset.univ.filter (fun q ↦ relabel (decode z) q = relabel (decode z) p)).card ≤
      num z (key z) := by
  let L := permList.filter (fun r ↦ decide (key z ≤ weights z r))
  have hl : L.Nodup := permList_nodup.filter _
  have hc : num z (key z) = L.toFinset.card := by
    rw [num_eq hz (key_lt z).le,List.countP_eq_length_filter,List.toFinset_card_of_nodup hl]
  let f (q : G) : Idx → Idx := p.1.symm.trans q.1
  rw [hc]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro q hq
    have he := (Finset.mem_filter.mp hq).2
    have h := key_relabel hz (undo he.symm)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_permList _,decide_eq_true h.le⟩)
  · intro q hq r hr he
    apply fibre_inj (decode_ne hz) ((Finset.mem_filter.mp hq).2.trans
      (Finset.mem_filter.mp hr).2.symm)
    apply Equiv.ext
    intro i
    simpa [f] using congrFun he (p.1 i)

theorem orbit_lower (hz : z ∈ reps) : size z ≤ (orbit z).card := by
  apply Nat.div_le_of_le_mul
  have hc : (Finset.univ : Finset G).card = 14400 := by
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin]
    decide
  rw [← hc]
  refine Finset.card_le_mul_card_image_of_maps_to (f := relabel (decode z))
    (fun p hp ↦ Finset.mem_image_of_mem _ hp) _ ?_
  intro A hA
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hA
  exact fibre_card hz p

end Rota.Field5.Binary.Orbit
