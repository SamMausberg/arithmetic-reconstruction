import Arithmetic.Rank.Comparisons.RankHomBackward
import Arithmetic.Rank.Operators.RankRatioInterval

/-!
Every amplified selector is the pencil with its integer coefficient
matrices. Square amplification tests already decide all rectangular
pencil tests, by zero padding the test matrices.
-/
namespace RankHom
open RankLinear RankUniversal.Postfix
noncomputable section
open Classical

variable {K : Type*} [Field K] {ι I J Y Z : Type}

def coeff (F : Selector I J) : I × I → Matrix J J ℤ :=
  fun p => Matrix.of fun j k => if F.pick j k = some p then 1 else 0

theorem coeff_cast (F : Selector I J) (p : I × I) (j k : J) :
    cast K (coeff F) p j k = if F.pick j k = some p then 1 else 0 := by
  simp [cast,coeff,apply_ite]

def rows (X : Matrix (I × Y) (I × Y) K) (p : I × I) : Matrix Y Y K :=
  X.submatrix (fun u => (p.1,u)) (fun v => (p.2,v))

def toInput (T : I × I → Matrix Y Y K) : Matrix (I × Y) (I × Y) K :=
  Matrix.of fun a b => T (a.1,b.1) a.2 b.2

theorem selector [Fintype I] (F : Selector I J) (X : Matrix (I × Y) (I × Y) K) :
    pencil (cast K (coeff F)) (rows X) = F.amp X := by
  ext ⟨j,u⟩ ⟨k,v⟩
  cases he : F.pick j k <;> simp [pencil,coeff_cast,he,Selector.amp,ite_mul,rows]

variable [Fintype ι] [Fintype J]

theorem pad_tests [Fintype Y] [Fintype Z]
    (A : ι → Matrix J J K) (T : ι → Matrix Y Z K) :
    let S : ι → Matrix (Y ⊕ Z) (Y ⊕ Z) K := fun i => cut (T i) Sum.getLeft? Sum.getRight?
    (pencil A S).rank = (pencil A T).rank := by
  intro S
  let f : J × (Y ⊕ Z) → Option (J × Y) :=
    fun p => p.2.getLeft?.map (fun y => (p.1,y))
  let g : J × (Y ⊕ Z) → Option (J × Z) :=
    fun p => p.2.getRight?.map (fun z => (p.1,z))
  have he : pencil A S = cut (pencil A T) f g := by
    ext ⟨j,y|y⟩ ⟨k,z|z⟩ <;> simp [pencil,cut,S,f,g]
  rw [he]
  exact cut_exact _ _ _ (fun p => (p.1,.inl p.2)) (fun p => (p.1,.inr p.2))
    (fun _ => rfl) (fun _ => rfl)

theorem square_tests (A B : ι → Matrix J J K) :
    Pencils A B ↔ ∀ n (T : ι → Matrix (Fin n) (Fin n) K),
      (pencil B T).rank ≤ (pencil A T).rank := by
  constructor
  · exact fun h _ T => h _ _ T
  · intro h Y Z _ _ T
    let e := Fintype.equivFin (Y ⊕ Z)
    let S : ι → Matrix (Y ⊕ Z) (Y ⊕ Z) K := fun i => cut (T i) Sum.getLeft? Sum.getRight?
    let V (i : ι) := Matrix.reindex e e (S i)
    have hv (D : ι → Matrix J J K) : (pencil D V).rank = (pencil D T).rank :=
      (Matrix.rank_reindex ((Equiv.refl J).prodCongr e) ((Equiv.refl J).prodCongr e)
        (pencil D S)).trans (pad_tests D T)
    rw [← hv,← hv]
    exact h _ _

theorem coefficients [Fintype I] (F G : Selector I J) :
    Order (cast K (coeff F)) (cast K (coeff G)) ↔
      ∀ n (X : Matrix (I × Fin n) (I × Fin n) K), (G.amp X).rank ≤ (F.amp X).rank := by
  rw [order_iff,square_tests]
  constructor
  · intro h n X
    rw [← selector,← selector]
    exact h _ _
  · intro h n T
    have he := h n (toInput T)
    rw [← selector,← selector] at he
    exact he

end
end RankHom
