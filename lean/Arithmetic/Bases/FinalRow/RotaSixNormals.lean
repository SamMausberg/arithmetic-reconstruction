import Arithmetic.Bases.FinalRow.RotaSixPartial
import Arithmetic.Bases.Exceptional.RotaBlockPlan

/-! A nonzero trial determinant preassigns a universal prefix. -/
noncomputable section
open Matrix Set
namespace Rota.Six
open Block
variable {K : Type*} [Field K]

lemma D_inj (i : I) : Function.Injective (D i) := by
  revert i
  decide +kernel

lemma D_degree (j : I) :
    (Finset.univ.filter (fun i : I => ∃ k : Fin 3, D i k = j)).card = 3 := by
  revert j
  decide +kernel

theorem D_mask : Mask (fun i => range (D i)) 3 := by
  constructor
  · intro i
    rw [ncard_range_of_injective (D_inj i)]
    simp
  intro j
  have he : {i | j ∈ range (D i)} =
      (↑(Finset.univ.filter (fun i : I => ∃ k : Fin 3, D i k = j)) : Set I) := by
    ext i
    simp [mem_range]
  rw [he, ncard_coe_finset, D_degree]

lemma trial_vanish (X Y : Mat K) (s t : Perm) (i j : I) (h : j ∉ range (D i)) :
    trial X Y s t i j = 0 := by
  have he (k : Fin 3) : j ≠ D i k := fun h' => h ⟨k,h'.symm⟩
  simp [trial,rowChoices,he]

def strip (i : I) (X : Mat K) (a : I) := fun j => X (D i j) a

def restricted (X Y Z : Mat K) (s t u : Perm) (i : I) :=
  Matrix.of ![strip i X (s i),strip i Y (t i),strip i Z (u i)]

lemma trial_mul (X Y Z : Mat K) (s t u : Perm) (i : I) :
    (trial X Y s t * Z) i (u i) = (restricted X Y Z s t u i).det := by
  rw [Matrix.mul_apply]
  rw [← Fintype.sum_of_injective _ (D_inj i)
    (fun j => trial X Y s t i (D i j) * Z (D i j) (u i)) _
    (fun j hj => by rw [trial_vanish X Y s t i j hj,zero_mul]) (fun _ => rfl)]
  have h10 := (D_inj i).ne (by decide : (1 : Fin 3) ≠ 0)
  have h20 := (D_inj i).ne (by decide : (2 : Fin 3) ≠ 0)
  have h21 := (D_inj i).ne (by decide : (2 : Fin 3) ≠ 1)
  rw [Fin.sum_univ_three,Matrix.det_fin_three]
  simp [trial,rowChoices,h10,h20,h21,two,sumL,restricted,strip]
  ring

lemma strip_eval (i : I) (v : I → K) (hv : ∀ j ∉ range (D i), v j = 0)
    (X : Mat K) (a : I) :
    strip i X a ⬝ᵥ (v ∘ D i) = evalCol X a v := by
  exact Fintype.sum_of_injective _ (D_inj i) _ _
    (fun j hj => by rw [hv j hj,mul_zero]) (fun _ => rfl)

lemma trial_plan {X Y : Mat K} {s t : Perm} (hn : (trial X Y s t).det ≠ 0) :
    Plan X Y := by
  refine ⟨_,s,t,D_mask,?_⟩
  intro Z hz
  obtain ⟨u,hu⟩ := entry_perm (trial X Y s t * Z) (by rw [det_mul]; exact mul_ne_zero hn hz)
  refine ⟨u,?_⟩
  intro i v hv h
  have hd : (restricted X Y Z s t u i).det ≠ 0 := by rw [← trial_mul]; exact hu i
  have hh : v ∘ D i = 0 := by
    apply det_kernel hd
    intro a
    fin_cases a
    · exact (strip_eval i v hv X _).trans (h 0)
    · exact (strip_eval i v hv Y _).trans (h 1)
    exact (strip_eval i v hv Z _).trans (h 2)
  funext j
  by_cases hj : j ∈ range (D i)
  · obtain ⟨k,rfl⟩ := hj
    exact congrFun hh k
  exact hv j hj

lemma failure_of_no_plan {X Y : Mat K} (h : ¬ Plan X Y) : Failure X Y := by
  intro e s t
  by_contra hn
  apply h
  apply Plan.move e
  have he : trial (X.submatrix e e) (Y.submatrix e e) (s.trans e.symm) (t.trans e.symm) =
      trial (rows e X) (rows e Y) s t := by
    ext i j
    simp [trial,rows]
  exact trial_plan (s := s.trans e.symm) (t := t.trans e.symm) (by rwa [he])

end Rota.Six
