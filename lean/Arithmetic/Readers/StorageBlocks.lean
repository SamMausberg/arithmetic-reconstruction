import Arithmetic.Readers.StorageExact

/-!
Cartesian blocks of reader kernels. Repeating every kernel N times
preserves finite joins and meets, and multiplies every rank by N.
-/
noncomputable section
open Module
open scoped Classical
namespace ExactStorage

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def block (N : ℕ) (A : Submodule K V) : Submodule K (Fin N → V) :=
  Submodule.pi Set.univ (fun _ : Fin N => A)

lemma mem_block {N : ℕ} {A : Submodule K V} {x : Fin N → V} :
    x ∈ block N A ↔ ∀ i, x i ∈ A := by simp [block,Submodule.mem_pi]

def contraction {N : ℕ} (W : Submodule K (Fin N → V)) : Submodule K V :=
  ⨅ i : Fin N, W.comap (LinearMap.single K (fun _ : Fin N => V) i)

/-- The largest one-copy kernel whose block is contained in W. -/
lemma block_gc (N : ℕ) :
    GaloisConnection (block (K:=K) (V:=V) N) contraction := by
  intro A W
  constructor
  · intro h v hv
    apply (Submodule.mem_iInf _).mpr
    intro i
    change Pi.single i v ∈ W
    apply h
    rw [mem_block]
    intro j
    by_cases e : j=i
    · subst j; simpa using hv
    · simp [Pi.single_eq_of_ne e]
  · intro h v hv
    rw [mem_block] at hv
    have idv : ∑ i, Pi.single i (v i) = v := by
      ext j
      rw [Finset.sum_apply,Fintype.sum_pi_single]
    rw [←idv]
    apply W.sum_mem
    intro i _
    exact (Submodule.mem_iInf _).mp (h (hv i)) i

lemma block_sup (N : ℕ) (A B : Submodule K V) :
    block N A ⊔ block N B = block N (A ⊔ B) := ((block_gc N).l_sup).symm

lemma block_inf (N : ℕ) (A B : Submodule K V) :
    block N A ⊓ block N B = block N (A ⊓ B) := by
  ext x
  simp [mem_block,forall_and]

lemma block_top (N : ℕ) :
    block N (⊤ : Submodule K V) = ⊤ := by ext; simp [mem_block]

def blockEquiv (N : ℕ) (A : Submodule K V) :
    ↥(block N A) ≃ₗ[K] (Fin N → A) where
  toFun x i := ⟨x.val i,mem_block.mp x.property i⟩
  invFun y := ⟨fun i => (y i).val,mem_block.mpr (fun i => (y i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section BlockRank
variable [FiniteDimensional K V]

lemma finrank_block (N : ℕ) (A : Submodule K V) :
    finrank K (block N A) = N * finrank K A := by
  rw [(blockEquiv N A).finrank_eq,finrank_pi_fintype]
  simp

lemma dim_block (N : ℕ) :
    dimV K (Fin N → V) = (N : ℝ) * dimV K V := by
  unfold dimV
  rw [finrank_pi_fintype]
  simp

lemma rd_block (N : ℕ) (A : Submodule K V) :
    rd (block N A) = (N : ℝ) * rd A := by
  rw [rd,finrank_block,Nat.cast_mul,rd]

lemma demand_block (N : ℕ) (A : Submodule K V) :
    demand (block N A) = N * demand A := by
  unfold demand
  rw [finrank_block,finrank_pi_fintype,Nat.mul_sub]
  simp

lemma defect_block (N : ℕ) (A B D E : Submodule K V) :
    defect (block N A) (block N B) (block N D) (block N E) =
      (N : ℝ) * defect A B D E := by
  simp only [defect,share,cross,near,pool,block_sup,block_inf,rd_block,mul_sub,mul_add]

lemma base_block (N : ℕ) (A B D E : Submodule K V) :
    base (block N A) (block N B) (block N D) (block N E) =
      (N : ℝ) * base A B D E := by
  simp only [base,deep,totalRest,rest,sixShares,share,cross,near,block_sup,block_inf,
    rd_block,dim_block,mul_sub,mul_add]

theorem fourRate_block (N : ℕ) (A B D E : Submodule K V) :
    fourRate (block N A) (block N B) (block N D) (block N E) =
      (N : ℝ) * fourRate A B D E := by
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  simp only [fourRate,largestDefect,totalDefect,base_block,defect_block,
    mul_max_of_nonneg _ _ hn,mul_add,←mul_div_assoc]

end BlockRank
end ExactStorage
end
