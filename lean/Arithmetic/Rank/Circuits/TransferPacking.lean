import Arithmetic.Rank.Circuits.TransferBasic

/-!
Packing mutually forbidden vertices, taking coordinate pieces, and reducing
a family of factors to the range of its principal matrix.
-/

namespace RankGap.Transfer

open Module Vertex

noncomputable section

variable {α β K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

def collect (v : α → Vertex K V W) : W →ₗ[K] (α → V) :=
  LinearMap.pi (fun i => (v i).L)

def combine [Fintype α] (v : α → Vertex K V W) : (α → V) →ₗ[K] W :=
  ∑ i, (v i).Q ∘ₗ LinearMap.proj i

@[simp] theorem collect_apply (v : α → Vertex K V W) (x : W) (i : α) :
    collect v x i = (v i).L x := rfl

theorem combine_apply [Fintype α] (v : α → Vertex K V W) (x : α → V) :
    combine v x = ∑ i, (v i).Q (x i) := by
  simp only [combine, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

theorem combine_single [Fintype α] [DecidableEq α] (v : α → Vertex K V W) (i : α) (x : V) :
    combine v (Pi.single i x) = (v i).Q x := by
  rw [combine_apply, Fintype.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j ji
    rw [Pi.single_eq_of_ne ji,map_zero]

theorem combine_killed [Fintype α] (v : α → Vertex K V W) (L : W →ₗ[K] V)
    (h : ∀ i x, L ((v i).Q x) = 0) (x : α → V) :
    L (combine v x) = 0 := by
  simp only [combine_apply, map_sum, h, Finset.sum_const_zero]

def pack [Fintype α] (v : α → Vertex K V W)
    (h : ∀ i j, i ≠ j → (v i).forbids (v j)) : Vertex K (α → V) W where
  Q := combine v
  L := collect v
  diag := by
    intro x
    funext i
    rw [collect_apply, combine_apply, map_sum, Fintype.sum_eq_single i]
    · exact (v i).diag _
    · intro j ji
      exact h i j (Ne.symm ji) _

variable (K V) in
def coordinate [DecidableEq α] (i : α) : Vertex K V (α → V) where
  Q := LinearMap.single K (fun _ : α => V) i
  L := LinearMap.proj i
  diag := by intro x; change (Pi.single i x : α → V) i = x; rw [Pi.single_eq_same]

def piece [DecidableEq α] (v : Vertex K (α → V) W) (i : α) := v.part (coordinate K V i)

theorem pieces_off [DecidableEq α] (v : Vertex K (α → V) W) {i j : α} (h : i ≠ j) :
    (piece v i).forbids (piece v j) := by
  intro x
  change (v.L (v.Q (Pi.single j x))) i = 0
  rw [v.diag, Pi.single_eq_of_ne h]

theorem piece_of_pack [Fintype α] [DecidableEq α] (v : α → Vertex K V W)
    (h : ∀ i j, i ≠ j → (v i).forbids (v j)) (i : α) : piece (pack v h) i = v i := by
  have eq : (combine v ∘ₗ (coordinate K V i).Q) = (v i).Q := by
    apply LinearMap.ext
    intro x
    exact combine_single v i x
  have eq' : (coordinate K V i).L ∘ₗ collect v = (v i).L := rfl
  simp only [piece, part, pack, eq, eq']

def principal [Fintype α] (v : α → Vertex K V W) :=
  collect v ∘ₗ combine v

abbrev Reduced [Fintype α] (v : α → Vertex K V W) := LinearMap.range (principal v)

theorem column_mem [Fintype α] (v : α → Vertex K V W) (i : α) (x : V) :
    collect v ((v i).Q x) ∈ Reduced v := by
  classical
  exact ⟨Pi.single i x, by simp only [principal, LinearMap.comp_apply, combine_single]⟩

def reduce [Fintype α] (v : α → Vertex K V W) (i : α) : Vertex K V (Reduced v) where
  Q := (collect v ∘ₗ (v i).Q).codRestrict (Reduced v) (column_mem v i)
  L := (LinearMap.proj i : (α → V) →ₗ[K] V) ∘ₗ (Reduced v).subtype
  diag := (v i).diag

theorem reduce_matches [Fintype α] {P : SimpleGraph α} {v : α → Vertex K V W}
    (h : Matches P v) : Matches P (reduce v) :=
  fun i j ne bad => h i j ne bad

theorem lift_exists [Fintype α] (v : α → Vertex K V W) :
    ∃ g : Reduced v →ₗ[K] (α → V), (principal v).rangeRestrict ∘ₗ g = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_rangeRestrict _))

def lift [Fintype α] (v : α → Vertex K V W) : Reduced v →ₗ[K] W :=
  combine v ∘ₗ (lift_exists v).choose

theorem lift_read [Fintype α] (v : α → Vertex K V W) (z : Reduced v) :
    collect v (lift v z) = z.val :=
  congrArg Subtype.val (DFunLike.congr_fun (lift_exists v).choose_spec z)

theorem lift_zero [Fintype α] (v : α → Vertex K V W) (L : W →ₗ[K] V)
    (h : ∀ i x, L ((v i).Q x) = 0) (z : Reduced v) : L (lift v z) = 0 :=
  combine_killed v L h _

end
end RankGap.Transfer
