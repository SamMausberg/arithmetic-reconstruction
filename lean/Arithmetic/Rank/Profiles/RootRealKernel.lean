import Arithmetic.Rank.Profiles.RootRealBoard

/-!
# Objective columns and rows

Given any family of idempotents, take the product of their kernels. At each
spot the column injects the kernel, and the row projects onto it using 1-E.
No basis choice or assumption of simultaneous diagonalizability is needed.
-/

namespace RankGap.Decoder.Observation

open Module Transfer Vertex

noncomputable section

variable {σ K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

abbrev Free (E : σ → End K V) := ∀ i, ↥(LinearMap.ker (E i))

variable (E : σ → End K V) (idE : ∀ i, E i * E i = E i)

def inject : Free E →ₗ[K] (σ → V) :=
  LinearMap.pi (fun i => (LinearMap.ker (E i)).subtype ∘ₗ LinearMap.proj i)

def trim (i : σ) : V →ₗ[K] LinearMap.ker (E i) :=
  (1-E i : End K V).codRestrict (LinearMap.ker (E i)) (by
    intro x
    rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,map_sub,
      ← Module.End.mul_apply,idE,sub_self])

def project : (σ → V) →ₗ[K] Free E :=
  LinearMap.pi (fun i => trim E idE i ∘ₗ LinearMap.proj i)

@[simp] theorem inject_apply (x : Free E) (i : σ) : inject E x i = (x i).val := rfl

@[simp] theorem project_apply (x : σ → V) (i : σ) :
    (project E idE x i).val = x i - E i (x i) := rfl

def freeVertex : Vertex K (Free E) (σ → V) where
  Q := inject E
  L := project E idE
  diag := by
    intro x
    funext i
    apply Subtype.ext
    change (project E idE (inject E x) i).val = (x i).val
    rw [project_apply,inject_apply,LinearMap.mem_ker.mp (x i).property,sub_zero]

variable [Fintype σ]

theorem dimension [FiniteDimensional K V] :
    finrank K (Free E) + ∑ i, rk (E i) = Fintype.card σ * finrank K V := by
  unfold Free
  rw [finrank_pi_fintype,← Finset.sum_add_distrib]
  have eq (i : σ) : finrank K (LinearMap.ker (E i)) + rk (E i) = finrank K V :=
    (add_comm _ _).trans (rk_null (E i))
  simp only [eq,Finset.sum_const,Finset.card_univ,smul_eq_mul]

variable (s : σ → Vertex K V W) (off : ∀ i j, i ≠ j → (s i).forbids (s j))

def objective : Vertex K (Free E) W := (pack s off).part (freeVertex E idE)

/-- A row must kill each embedded kernel. A column must land in the image
of each idempotent when projected to that spot. -/
def Safe (x : Vertex K V W) (i : σ) : Prop :=
  (∀ v : LinearMap.ker (E i), x.L ((s i).Q v.val) = 0) ∧
  (∀ v, E i ((s i).L (x.Q v)) = (s i).L (x.Q v))

omit [Fintype σ] in
theorem safe_apart (x : Vertex K V W) (i : σ) (h : (s i).apart x) : Safe E s x i := by
  constructor
  · intro v
    exact h.2 _
  · intro v
    rw [h.1,map_zero]

theorem hits (x : Vertex K V W) (h : ∀ i, Safe E s x i) :
    x.zeroPair (objective E idE s off) := by
  constructor
  · intro z
    change x.L (combine s (inject E z)) = 0
    rw [combine_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    exact (h i).1 (z i)
  · intro v
    funext i
    apply Subtype.ext
    change (project E idE (collect s (x.Q v)) i).val = 0
    rw [project_apply,collect_apply,(h i).2,sub_self]

end
end RankGap.Decoder.Observation
