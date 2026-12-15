import Arithmetic.Foundations.Completion.FiniteRows16

/-!
The bound 2m+2 in both principal tests is necessary.
The same zero-diagonal symmetric matrix works over every field.
We use an identity minor with columns depending on the projective choices.
After a deletion the remaining edges have an ordinary Gram factorization.
-/

open Matrix Projective16 FiniteRows16

namespace Match16
noncomputable section

variable (F : Type*) [Field F] (m : ℕ)

abbrev Vertex (m : ℕ) := Fin (m+1) × Bool

def edges : Matrix (Vertex m) (Vertex m) F := Matrix.of fun i j =>
  if i.1 = j.1 ∧ i.2 ≠ j.2 then 1 else 0

lemma count : Fintype.card (Vertex m) = 2*m+2 := by
  simp [Vertex]
  omega

lemma symm : (edges F m)ᵀ = edges F m := by
  ext i j
  simp [edges, eq_comm]

lemma zero (i : Vertex m) : edges F m i i = 0 := by simp [edges]

lemma minor {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι ι F)
    (f g : κ → ι) : (A.submatrix f g).rank ≤ A.rank := by
  let I := Equiv.refl ι
  let J := Equiv.refl κ
  have one := Matrix.rank_submatrix_le f I A
  have two := Matrix.rank_submatrix_le g J (A.submatrix f I)ᵀ
  rw [Matrix.rank_transpose] at two
  have eq : ((A.submatrix f I)ᵀ).submatrix g J = (A.submatrix f g)ᵀ := rfl
  rw [eq, Matrix.rank_transpose] at two
  exact two.trans one

/-- One pivot in every edge, even if one or both rows are vertical. -/
theorem full (t : Vertex m → Option F) :
    m < (rows (edges F m) t).rank := by
  let f := fun i : Fin (m+1) => (i,false)
  let g := fun i : Fin (m+1) => (i,(t (i,false)).isSome)
  have e : (rows (edges F m) t).submatrix f g = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      cases ht : t (i,false) <;> simp [f,g,rows,edges,ht]
    cases ht : t (i,false) <;> simp [f,g,rows,edges,ht,h]
  have le := minor F (rows (edges F m) t) f g
  rw [e,rank_one,Fintype.card_fin] at le
  exact le

theorem full_finite (S : Vertex m → Set F) :
    ¬fits (edges F m) S m := by
  rintro ⟨d,_,hr⟩
  have h := full F m (fun i => some (-d i))
  rw [equality] at h
  exact (not_lt_of_ge hr) h

lemma same_pair (u v p : Vertex m) (ne : u ≠ v) (left : u ≠ p) (right : v ≠ p)
    (eq : u.1 = v.1) : u.2 ≠ v.2 ∧ u.1 ≠ p.1 := by
  have sides : u.2 ≠ v.2 := fun h => ne (Prod.ext eq h)
  refine ⟨sides,?_⟩
  intro e
  have a : u.2 ≠ p.2 := fun h => left (Prod.ext e h)
  have b : v.2 ≠ p.2 := fun h => right (Prod.ext (eq.symm.trans e) h)
  cases h₁ : u.2 <;> cases h₂ : v.2 <;> cases h₃ : p.2 <;>
    simp_all

variable {n : ℕ}

def load (f : Fin n → Vertex m) (p : Vertex m) :
    Matrix (Fin n) (Rest p.1) F := Matrix.of fun i k =>
  if k.val = (f i).1 then 1 else 0

lemma off_diag (f : Fin n → Vertex m) (inj : Function.Injective f)
    (p : Vertex m) (miss : ∀ i, f i ≠ p) (i j : Fin n) (ne : i ≠ j) :
    (load F m f p * (load F m f p)ᵀ) i j = edges F m (f i) (f j) := by
  rw [Matrix.mul_apply]
  by_cases eq : (f i).1 = (f j).1
  · obtain ⟨sides,far⟩ := same_pair m _ _ _ (inj.ne ne) (miss i) (miss j) eq
    let k : Rest p.1 := ⟨(f i).1,far⟩
    rw [Finset.sum_eq_single k]
    · simp [load,k,edges,eq,sides]
    · intro l _ h
      have e : l.val ≠ (f i).1 := fun a => h (Subtype.ext a)
      simp [load,e]
    · simp
  simp only [edges,of_apply,eq,false_and,if_false]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k.val = (f i).1
  · simp [load,h,eq]
  simp [load,h]

theorem proper (f : Fin n → Vertex m) (inj : Function.Injective f)
    (small : n < 2*m+2) :
    fits ((edges F m).submatrix f f) (fun _ => Set.univ) m := by
  have miss : ¬Function.Surjective f := by
    intro h
    have c := Fintype.card_le_of_surjective f h
    rw [count,Fintype.card_fin] at c
    omega
  unfold Function.Surjective at miss
  push_neg at miss
  obtain ⟨p,hp⟩ := miss
  let L := load F m f p
  let d := fun i => (L * Lᵀ) i i
  refine ⟨d, fun _ => Set.mem_univ _, ?_⟩
  have e : (edges F m).submatrix f f + diagonal d = L * Lᵀ := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [zero,d]
    simp only [Matrix.add_apply,submatrix_apply,diagonal_apply_ne _ h,add_zero]
    exact (off_diag F m f inj p hp i j h).symm
  rw [e]
  apply (rank_mul_le_left L Lᵀ).trans
  apply L.rank_le_card_width.trans
  have c := Fintype.card_subtype_compl (fun i => i = p.1)
  rw [Fintype.card_subtype_eq,Fintype.card_fin] at c
  exact c.le.trans (by omega)

theorem proper_projective (f : Fin n → Vertex m) (inj : Function.Injective f)
    (small : n < 2*m+2) :
    ∃ t, (rows ((edges F m).submatrix f f) t).rank ≤ m := by
  obtain ⟨d,_,hr⟩ := proper F m f inj small
  exact ⟨fun i => some (-d i),by rw [equality]; exact hr⟩

end
end Match16
