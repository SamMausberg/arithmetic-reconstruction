import Arithmetic.Rank.Pairs.RankFourBound

/-!
Four subspaces in frame coordinates. Repeating the last label does
not change the tensor rank, so all five-column computations apply.
-/
noncomputable section
namespace RankFour
open Matrix Module RankLoop
open scoped Matrix
variable {D U V Y Z K : Type} [Field K]

abbrev Arrangement (D K : Type) := Fin 4 → Matrix (D ⊕ D) D K

def Complementary [Fintype D] [DecidableEq D] (M : Arrangement D K) :=
  ∀ i j, i ≠ j → IsUnit (fromCols (M i) (M j))

def matrix (A : Fin 4 → Matrix V U K) (B : Fin 4 → Matrix Y Z K) :
    Matrix (V × Y) ((Fin 4 × U) × Z) K :=
  Matrix.of fun p q => A q.1.1 p.1 q.1.2 * B q.1.1 p.2 q.2

def d [Fintype U] [Fintype Z] (A : Fin 4 → Matrix V U K) (B : Fin 4 → Matrix Y Z K) :=
  (matrix A B).rank

def index (i : Fin 5) : Fin 4 := ⟨min i.val 3,by omega⟩
@[simp] theorem index_cast (i : Fin 4) : index i.castSucc = i := by
  ext; simp [index]; omega

def extend {W : Type} (A : Fin 4 → W) := A ∘ index

theorem duplicate [Fintype U] [Fintype V] [Fintype Y] [Fintype Z]
    (A : Fin 4 → Matrix V U K) (B : Fin 4 → Matrix Y Z K) :
    RankStar.d (extend A) (extend B) = d A B := by
  let f : (Fin 5 × U) × Z → (Fin 4 × U) × Z :=
    fun p => ((index p.1.1,p.1.2),p.2)
  have hf : Function.Surjective f := by
    rintro ⟨⟨i,u⟩,z⟩
    exact ⟨((i.castSucc,u),z),by simp [f]⟩
  have he : RankHom.pencil (RankStar.bundle (extend A)) (extend B) =
      (matrix A B).submatrix id f := by
    ext ⟨v,y⟩ ⟨⟨i,u⟩,z⟩
    rw [RankStar.pencil_apply]
    rfl
  rw [RankStar.d,he]
  exact RankUniversal.Postfix.sampled_eq _ Function.surjective_id hf

variable [DecidableEq D] [DecidableEq Y]

def frame (M : Matrix D D K) : Arrangement D K :=
  ![fromRows 1 0, fromRows 0 1, fromRows 1 1, fromRows 1 M]

def probes (T : Matrix D D K) : Arrangement D K :=
  ![fromRows 0 1, fromRows 1 0, fromRows (-1) 1, fromRows (-Tᵀ) 1]

theorem extend_frame (M : Matrix D D K) : extend (frame M) = RankStar.frame (pair M) := by
  funext i; fin_cases i <;> rfl

theorem extend_probes (T : Matrix D D K) : extend (probes T) = RankStar.probes (pair T) := by
  funext i; fin_cases i <;> rfl

variable [Fintype D] [Fintype Y] [Fintype Z]

def family (L P : Matrix D D K) : Arrangement D K :=
  ![fromRows 1 0, fromRows 0 1, fromRows 1 L, fromRows 1 P]

theorem family_iff (L P : Matrix D D K) :
    Complementary (family L P) ↔ IsUnit L ∧ IsUnit P ∧ IsUnit (P-L) := by
  constructor
  · intro h
    have h₁ := h 0 2 (by decide)
    have h₂ := h 0 3 (by decide)
    have h₃ := h 2 3 (by decide)
    simp [family,RankStar.slopes] at h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  · rintro ⟨h₁,h₂,h₃⟩
    have hh (i j : Fin 4) (hij : i < j) :
        IsUnit (fromCols (family L P i) (family L P j)) := by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      all_goals simp [family,RankStar.slopes,h₁,h₂,h₃,RankStar.vertical']
    intro i j hij
    rcases hij.lt_or_gt with hlt|hgt
    · exact hh i j hlt
    · rw [RankStar.swap_cols]
      exact hh j i hgt

theorem frame_iff (M : Matrix D D K) : Complementary (frame M) ↔ Position M := by
  change Complementary (family 1 M) ↔ _
  simp [family_iff,Position]

theorem probes_iff (M : Matrix D D K) : Complementary (probes M) ↔ Position M := by
  let B := family (-1) (-Mᵀ)
  let e := Equiv.sumComm D D
  have he (i : Fin 4) : probes M i = (B i).submatrix e id := by
    fin_cases i <;> ext (j|j) k <;> rfl
  have hc : Complementary (probes M) ↔ Complementary B := by
    have aux (i j : Fin 4) :
        fromCols (probes M i) (probes M j) =
          (fromCols (B i) (B j)).submatrix e (Equiv.refl _) := by
      rw [he,he]; ext a (b|b) <;> rfl
    simp only [Complementary,aux,isUnit_submatrix_equiv]
  rw [hc]
  unfold B
  rw [family_iff,show -Mᵀ - -1 = -(M-1)ᵀ by rw [transpose_sub,transpose_one]; abel,
    IsUnit.neg_iff (M-1)ᵀ,isUnit_transpose]
  simp [Position,isUnit_transpose]

theorem defect (A : Matrix D D K) (T : Matrix Y Y K) :
    d (frame A) (probes T) + finrank K (Hom (pair A) (pair T)) =
      4 * Fintype.card D * Fintype.card Y := by
  rw [←duplicate,extend_frame,extend_probes]
  exact RankStar.defect _ _

omit [DecidableEq Y] in
theorem forward {A B : Matrix D D K} (h : RankLoop.Order (pair A) (pair B))
    (T : Fin 4 → Matrix Y Z K) :
    d (frame B) T ≤ d (frame A) T := by
  rw [←duplicate,←duplicate,extend_frame,extend_frame]
  exact RankStar.forward h _

end RankFour
