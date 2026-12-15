import Arithmetic.Bases.Exceptional.RotaBlockLift
import Arithmetic.Bases.FinalRow.RotaFieldThree

/-! Rank three supplies a base case when the exceptional rows are all given. -/
noncomputable section
namespace Rota.Block
open Matrix
open scoped Classical
variable {I J H K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

open Set
variable {P : Type*} [Fintype P] {known : P → Prop} {k : ℕ}

def twoKnown (a : Fin 3) : Prop := a ≠ 2

lemma build (H : ∀ X Y : Sq I K, X.det ≠ 0 → Y.det ≠ 0 →
    ∃ (D : I → Set I) (s t : Equiv.Perm I), Mask D 3 ∧
      ∀ Z : Sq I K, Z.det ≠ 0 → ∃ u : Equiv.Perm I, ∀ i (v : I → K),
        (∀ j ∉ D i, v j = 0) → evalCol X (s i) v = 0 →
        evalCol Y (t i) v = 0 → evalCol Z (u i) v = 0 → v = 0) :
    Case I K twoKnown := by
  intro X hx
  obtain ⟨D,s,t,hd,ht⟩ := H (X 0) (X 1) (hx 0) (hx 1)
  refine ⟨D,![s,t,s],by simpa only [Fintype.card_fin] using hd,?_⟩
  intro Y hy he
  obtain ⟨u,hu⟩ := ht (Y 2) (hy 2)
  refine ⟨![s,t,u],?_,?_⟩
  · intro a ha
    fin_cases a
    · rfl
    · rfl
    · exact (ha rfl).elim
  intro i v hv hz
  apply hu i v hv
  · rw [← he 0 (by unfold twoKnown; decide)]
    exact hz 0
  · rw [← he 1 (by unfold twoKnown; decide)]
    exact hz 1
  exact hz 2

theorem rank_three : Case (Fin 3) K (fun _ : Fin 3 => True) := by
  intro X hx
  obtain ⟨p,q,r,h⟩ := Rota.three _ _ _ (hx 0) (hx 1) (hx 2)
  let D : Fin 3 → Set (Fin 3) := fun _ => univ
  let s : Fin 3 → Equiv.Perm (Fin 3) := ![p,q,r]
  have hd : Mask D (Fintype.card (Fin 3)) := by
    constructor <;> intro i <;> simp [D]
  refine ⟨D,s,hd,?_⟩
  intro Y _ he
  have hy : Y = X := funext (fun a => he a trivial)
  subst Y
  refine ⟨s,fun _ _ => rfl,?_⟩
  intro i v _ hz
  apply det_kernel (h i)
  intro a
  fin_cases a
  · exact hz 0
  · exact hz 1
  exact hz 2

end Rota.Block
