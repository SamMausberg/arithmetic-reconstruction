import Arithmetic.Readers.StorageSides
import Arithmetic.Readers.StorageLPTypes

/-!
A pair-only construction at every block length. The two-copy optimum
of this construction is governed by the integer double-cover problem.
No hypothesis on triple intersections is needed for the construction.
-/
noncomputable section
open scoped Classical
namespace ExactStorage
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]
variable (A : I → Submodule K V)

def workload := remaining A (fun _ => ⊤)

lemma workload_eq : workload A = ∑ i, (dimV K V - rd (A i)) := by
  simp only [workload,remaining,rd_top]

variable [DecidableEq I]

def flagValue (s : Finset (I × I)) := ∑ i, (rd (sideCut A i s) - rd (A i))

variable [FiniteDimensional K V]

def doubledSaving := (outRank A).doubleOpt

def pairRate := workload A - (doubledSaving A : ℝ) / 2

lemma flagValue_eq (s : Finset (I × I)) :
    flagValue A s = workload A - outRank A s := by
  rw [outRank_cost,workload_eq,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma flag_block (N : ℕ) (s : Finset (I × I)) :
    flagValue (fun i => block N (A i)) s = (N : ℝ) * flagValue A s := by
  simp only [flagValue,sideCut_block,rd_block,Finset.mul_sum,mul_sub]

omit [DecidableEq I] in
lemma workload_block (N : ℕ) :
    workload (fun i => block N (A i)) = (N : ℝ) * workload A := by
  simp only [workload_eq,dim_block,rd_block,Finset.mul_sum,mul_sub]

/-- The dual flag certificate is attained by a normalized cut. -/
theorem pair_certificate :
    ∃ j : Finset (I × I), j ⊆ opposite j ∧
      flagValue A j + flagValue A (opposite j) = 2 * pairRate A := by
  obtain ⟨x,j,_,_,_,n,m⟩ := (outRank A).double_solution
  refine ⟨j,n,?_⟩
  rw [flagValue_eq,flagValue_eq,pairRate,doubledSaving,←m,Nat.cast_add]
  ring

lemma flag_le (j : Finset (I × I)) :
    flagValue A j + flagValue A (opposite j) ≤ 2 * pairRate A := by
  have h : ((outRank A).doubleOpt : ℝ) ≤ (outRank A j : ℝ) + outRank A (opposite j) := by
    exact_mod_cast (outRank A).doubleOpt_le j
  rw [flagValue_eq,flagValue_eq,pairRate,doubledSaving]
  linarith only [h]

lemma scaled_layout {x : I × I → ℕ}
    (f : (outRank A).Feasible Finset.univ x) (g : (outRank A).reverse.Feasible Finset.univ x)
    (N : ℕ) :
    Layout (fun i => block N (A i)) (fun _ => ⊤) (fun e => N / 2 * x e) := by
  refine ⟨fun _ => le_top,?_⟩
  intro i s _
  rw [pair_rank_block]
  have eq (e : I × I) :
      rowCount (fun j => N / 2 * x j) i e = N / 2 * rowCount x i e := by
    unfold rowCount
    split <;> simp
  simp only [eq,← Finset.mul_sum]
  have b := Nat.mul_le_mul_left (N/2) (row_capacity A f g i s)
  rw [←Nat.mul_assoc] at b
  exact b.trans (Nat.mul_le_mul_right _ (by omega))

theorem pair_bank (N : ℕ) :
    ∃ S : Bank K (Fin N → V),
      (S.card : ℝ) ≤ N * workload A - ((N/2 : ℕ) : ℝ) * doubledSaving A ∧
      ∀ i, Detect S ⊤ (block N (A i)) := by
  obtain ⟨x,j,f,g,k,_⟩ := (outRank A).double_solution
  have p := (scaled_layout A f g N).realize _ rfl
  rw [←Finset.mul_sum,k,Nat.cast_mul] at p
  obtain ⟨S,hS,r⟩ := p.attain
  refine ⟨S,?_,r⟩
  rw [←workload_block]
  exact hS

theorem even_pair_bank (n : ℕ) :
    ∃ S : Bank K (Fin (2*n) → V), (S.card : ℝ) ≤ 2 * n * pairRate A ∧
      ∀ i, Detect S ⊤ (block (2*n) (A i)) := by
  obtain ⟨S,hS,r⟩ := pair_bank A (2*n)
  rw [Nat.mul_div_cancel_left n (by norm_num : 0 < 2), Nat.cast_mul,Nat.cast_ofNat] at hS
  refine ⟨S,?_,r⟩
  rw [pairRate]
  linarith only [hS]

theorem pair_fixed (N : ℕ) :
    ∃ S : Bank K (Fin N → V),
      (S.card : ℝ) ≤ N * workload A - ((N/2 : ℕ) : ℝ) * doubledSaving A ∧
      ∀ i, HasFixed S (block N (A i)) := by
  obtain ⟨S,hS,r⟩ := pair_bank A N
  exact ⟨S,hS,fun i => (r i).fixed⟩

theorem pair_lp_upper :
    ∃ z : Finset I → ℝ, TypeLP A z ∧ ∑ t, z t ≤ pairRate A := by
  obtain ⟨S,hS,r⟩ := pair_bank A 2
  obtain ⟨z,hz,t⟩ := lp_of_bank (by norm_num) r
  refine ⟨z,hz,?_⟩
  norm_num at hS t
  rw [pairRate]
  linarith only [hS,t]

end ExactStorage
end
