import Arithmetic.Readers.StorageFormula

/-!
Integer loss allocation for four readers. Each of six edges loses
some units of pair capacity. The four required incident losses are the
local dependencies. At most one demand needs to be increased before
pairing all remaining units.
-/
noncomputable section
open Module
namespace ExactStorage

/-- An explicit integral coupling of two pairs of margins. -/
lemma couple_four (a b d e : ℕ) (h : a + b = d + e) :
    ∃ p q r s : ℕ, p + q = a ∧ r + s = b ∧ p + r = d ∧ q + s = e := by
  refine ⟨min a d, a - d, d - a, min b e, ?_⟩
  omega

/-- Loopless multigraph with given four degrees, in the edge order
AB, AD, AE, BD, BE, DE. -/
lemma degree_four (a b d e t : ℕ)
    (h : a+b+d+e = 2*t) (ha : a ≤ t) (hb : b ≤ t) (hd : d ≤ t) (he : e ≤ t) :
    ∃ u v w x y z : ℕ, u+v+w = a ∧ u+x+y = b ∧ v+x+z = d ∧ w+y+z = e ∧
      u+v+w+x+y+z = t := by
  let u := a+b-t
  let z := d+e-t
  have k : (a-u)+(b-u) = (d-z)+(e-z) := by unfold u z; omega
  obtain ⟨v,w,x,y,p,q,r,s⟩ := couple_four _ _ _ _ k
  exact ⟨u,v,w,x,y,z,by unfold u z at *; omega⟩

def lossTotal (a b d e : ℕ) :=
  max (max (max a b) (max d e)) ((a+b+d+e+1)/2)

lemma pad_degrees (a b d e : ℕ) :
    ∃ a' b' : ℕ, a ≤ a' ∧ b ≤ b' ∧ (a=a' ∨ b=b') ∧
      a' + b' + d + e = 2*lossTotal a b d e ∧ a' ≤ lossTotal a b d e ∧
      b' ≤ lossTotal a b d e ∧ d ≤ lossTotal a b d e ∧ e ≤ lossTotal a b d e := by
  let t := lossTotal a b d e
  have h : max (max a b) (max d e) ≤ t := le_max_left _ _
  have p : (a+b+d+e+1)/2 ≤ t := le_max_right _ _
  have u : a ≤ t ∧ b ≤ t ∧ d ≤ t ∧ e ≤ t := by
    simp only [max_le_iff] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  rcases le_total a b with f|f
  · have q : t ≤ b+d+e := by
      unfold t lossTotal
      simp only [max_le_iff]
      omega
    exact ⟨2*t-b-d-e,b,by unfold t at *; omega⟩
  · have q : t ≤ a+d+e := by
      unfold t lossTotal
      simp only [max_le_iff]
      omega
    exact ⟨a,2*t-a-d-e,by unfold t at *; omega⟩

theorem allocate (a b d e : ℕ) :
    ∃ u v w x y z : ℕ,
      u ≤ max a b ∧ v ≤ max a d ∧ w ≤ max a e ∧
      x ≤ max b d ∧ y ≤ max b e ∧ z ≤ max d e ∧
      a ≤ u+v+w ∧ b ≤ u+x+y ∧ d ≤ v+x+z ∧ e ≤ w+y+z ∧
      u+v+w+x+y+z = lossTotal a b d e := by
  obtain ⟨a',b',ha,hb,h,hp,p,q,r,s⟩ := pad_degrees a b d e
  obtain ⟨u,v,w,x,y,z,ga,gb,gd,ge,t⟩ := degree_four _ _ _ _ _ hp p q r s
  refine ⟨u,v,w,x,y,z,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,t⟩ <;> omega

/-- Rounding the half-sum term commutes with adding the integral base. -/
lemma lossTotal_le {a b d e bnd : ℕ} {base : ℝ}
    (hc : ∃ z : ℤ, (z : ℝ) = base)
    (h : base + max (max (max (a : ℝ) b) (max (d : ℝ) e)) ((a+b+d+e : ℝ)/2) ≤ bnd) :
    base + (lossTotal a b d e : ℝ) ≤ bnd := by
  obtain ⟨z,rfl⟩ := hc
  rw [←le_sub_iff_add_le',max_le_iff] at h
  rw [←le_sub_iff_add_le',lossTotal,Nat.cast_max,max_le_iff]
  refine ⟨by simpa only [Nat.cast_max] using h.1, ?_⟩
  have hm : (a : ℝ)+b+d+e ≤ 2*((bnd : ℝ) - z) := by linarith only [h.2]
  have hn : (a : ℤ)+b+d+e ≤ 2*((bnd : ℤ) - z) := by exact_mod_cast hm
  have hi : (((a+b+d+e+1)/2 : ℕ) : ℤ) ≤ (bnd : ℤ)-z := by omega
  have hh := (Int.cast_le (R := ℝ)).mpr hi
  simpa only [Int.cast_sub, Int.cast_natCast] using hh

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def rankN (A : Submodule K V) := finrank K A

def shareN (A B D E : Submodule K V) :=
  rankN (cross A B D E) - rankN (A ⊔ B)

def defectN (A B D E : Submodule K V) :=
  rankN (cross A E B D) - rankN ((A ⊔ B) ⊓ (A ⊔ D) ⊔ (A ⊔ E))

variable (A B D E : Submodule K V)

lemma base_int : ∃ z : ℤ, (z : ℝ) = base A B D E := by
  let m := fun G : Submodule K V => (finrank K G : ℤ)
  let s := fun X Y Z T : Submodule K V => m (cross X Y Z T) - m (X ⊔ Y)
  let r := fun X Y Z T : Submodule K V => m (near X Y Z T) - m X
  refine ⟨(finrank K V : ℤ) - m (deep A B D E) +
    (r A B D E + r B A D E + r D A B E + r E A B D) -
    (s A B D E + s A D B E + s A E B D + s B D A E + s B E A D + s D E A B), ?_⟩
  simp only [m,s,r,base,totalRest,rest,sixShares,share,rd,dimV,Int.cast_add,
    Int.cast_sub,Int.cast_natCast]

variable [FiniteDimensional K V]

lemma shareN_cast : (shareN A B D E : ℝ) = share A B D E :=
  Nat.cast_sub (Submodule.finrank_mono (pair_le_cross A B D E))

lemma defectN_cast : (defectN A B D E : ℝ) = defect A B D E := by
  have q : (A ⊔ B) ⊓ (A ⊔ D) ⊔ (A ⊔ E) ≤ cross A E B D := by unfold cross; order
  rw [defectN,rankN,rankN,Nat.cast_sub (Submodule.finrank_mono q),defect_last]
  have p := rd_modular ((A ⊔ B) ⊓ (A ⊔ D)) (A ⊔ E)
  unfold share pool rd at *
  linarith only [p]

lemma two_defects_le :
    max (defectN A B D E) (defectN B A D E) ≤ shareN A B D E := by
  rw [← Nat.cast_le (α := ℝ), Nat.cast_max,defectN_cast,defectN_cast,shareN_cast]
  exact max_le (defect_le _ _ _ _) ((defect_le _ _ _ _).trans_eq (share12 B A D E))

lemma losses_ceiling :
    base A B D E + (lossTotal (defectN A B D E) (defectN B A D E)
      (defectN D A B E) (defectN E A B D) : ℝ) ≤ ⌈fourRate A B D E⌉₊ := by
  apply lossTotal_le (base_int A B D E)
  simp only [defectN_cast]
  exact Nat.le_ceil (fourRate A B D E)

end ExactStorage
end
