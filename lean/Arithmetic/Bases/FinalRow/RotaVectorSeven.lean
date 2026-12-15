import Arithmetic.Bases.Exceptional.RotaBlockPlan
import Arithmetic.Bases.FinalRow.RotaVectorThree
import Arithmetic.Bases.FinalRow.RotaSevenGood

/-!
# Seven and eleven

Choose three coordinates where the known rows already give independent
normals, leaving a four-dimensional problem with the two complementary
minors nonsingular. This choice precedes disclosure of the final row.
-/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

open Block

lemma normal_plan {X Y : Mat K} {p q : Perm} (h : (normals Xᵀ Yᵀ p q).det ≠ 0) :
    Plan X Y := by
  refine ⟨fun _ => univ,p,q,?_,?_⟩
  · constructor <;> intro i <;> simp [Tri]
  intro Z hz
  have he : (normals Xᵀ Yᵀ p q * Z).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero h hz
  obtain ⟨u,hu⟩ := entry_perm _ he
  refine ⟨u,?_⟩
  intro i v _ hv
  have hd : (Matrix.of ![Zᵀ (u i),Xᵀ (p i),Yᵀ (q i)]).det ≠ 0 := by
    rw [← det_cross]
    exact hu i
  apply det_kernel hd
  intro a
  fin_cases a
  · exact hv 2
  · exact hv 0
  exact hv 1

def inside (e f : Order) := f.trans e.symm

omit [Field K] in
lemma lo_eq (X : Big K) (e f : Order) : lo (change X e) (inside e f) = first X e f := by
  ext i j
  simp [change,lo,first,pick,inside]

omit [Field K] in
lemma hi_eq (X : Big K) (e f : Order) : hi (change X e) (inside e f) = last X e f := by
  ext i j
  simp [change,hi,last,inside]

set_option maxRecDepth 1800
set_option maxHeartbeats 1000000
theorem seven : Universal 7 K := by
  apply of_plans (I := Idx)
  intro X Y hx hy
  obtain ⟨e,f,g,p,q,hf,hg,h⟩ := Rota.Seven.usable (X := X) (Y := Y) hx hy
  apply Plan.move e
  change Plan (change X e) (change Y e)
  apply Plan.join (p := inside e f) (q := inside e g)
  · rw [lo_eq,lo_eq]
    exact normal_plan h
  rw [hi_eq,hi_eq]
  exact Case.plan rank_four hf hg

theorem eleven : Universal 11 K := Case.add rank_four seven

theorem universal {n : ℕ} (h : 4 ≤ n) (h6 : n ≠ 6) : Universal n K := by
  by_cases h7 : n = 7
  · subst n; exact seven
  by_cases h11 : n = 11
  · subst n; exact eleven
  exact large_of_four rank_four (by unfold covered; omega)

theorem universal_last {n : ℕ} (hn : 4 ≤ n) (h6 : n ≠ 6)
    (E : Sq (Fin n) K) (he : E.det ≠ 0)
    (U : Rows n K) (hu : ∀ a, Copies E (U a))
    (X Y : Sq (Fin n) K) (hx : X.det ≠ 0) (hy : Y.det ≠ 0) :
    ∃ (w : Fin (n-3) → Equiv.Perm (Fin n)) (s t : Equiv.Perm (Fin n)),
      ∀ Z : Sq (Fin n) K, Z.det ≠ 0 → ∃ u : Equiv.Perm (Fin n),
        Layout U ![X,Y,Z] w ![s,t,u] :=
  (universal hn h6).arrange (by omega) E he U hu X Y hx hy

end Rota.Seven
