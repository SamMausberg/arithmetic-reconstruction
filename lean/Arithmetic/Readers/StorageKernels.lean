import Mathlib.Order.ModularLattice
import Mathlib.Tactic.Order

/-!
Four-reader subspace identities in the kernel lattice.
For readers A,B,C,D the triple meet of observations corresponds
to a join of kernels. Thus common data is ordered by reverse inclusion.
-/
namespace ExactStorage
variable {L : Type*} [Lattice L]

/-- Sum of the two triple observations contained in the pair AB. -/
def cross (A B C D : L) := (A ⊔ B ⊔ C) ⊓ (A ⊔ B ⊔ D)

/-- All triple observations, as a kernel. -/
def deep (A B C D : L) := cross A B C D ⊓ cross C D A B

/-- Triple observations visible to the first reader. -/
def near (A B C D : L) := cross A B C D ⊓ (A ⊔ C ⊔ D)

/-- All pair observations visible to the first reader. -/
def pool (A B C D : L) := (A ⊔ B) ⊓ (A ⊔ C) ⊓ (A ⊔ D)

/-- The second test sees the pair AC and the omitted triple ABD. -/
def branch (A B C D : L) := (A ⊔ C) ⊓ (A ⊔ B ⊔ D)

variable (A B C D : L)

lemma cross_swap : cross A B C D = cross B A C D := by
  unfold cross; ac_rfl

lemma cross_tail : cross A B C D = cross A B D C := by
  unfold cross; ac_rfl

lemma deep12 : deep A B C D = deep B A C D := by
  unfold deep cross; ac_rfl

lemma deep23 : deep A B C D = deep A C B D := by
  unfold deep cross; ac_rfl

lemma deep34 : deep A B C D = deep A B D C := by
  unfold deep cross; ac_rfl

lemma near23 : near A B C D = near A C B D := by
  unfold near cross; ac_rfl

lemma near34 : near A B C D = near A B D C := by
  unfold near cross; ac_rfl

lemma pool23 : pool A B C D = pool A C B D := by
  unfold pool; ac_rfl

lemma pool34 : pool A B C D = pool A B D C := by
  unfold pool; ac_rfl

lemma deep_le_cross : deep A B C D ≤ cross A B C D := inf_le_left

lemma pair_le_cross : A ⊔ B ≤ cross A B C D := le_inf le_sup_left le_sup_left

lemma pool_le_pair : pool A B C D ≤ A ⊔ B :=
  inf_le_left.trans inf_le_left

lemma le_pool : A ≤ pool A B C D :=
  le_inf (le_inf le_sup_left le_sup_left) le_sup_left

lemma pool_le_cross : pool A B C D ≤ cross A B C D :=
  (pool_le_pair A B C D).trans (pair_le_cross A B C D)

lemma near_le_cross : near A B C D ≤ cross A B C D := inf_le_left

lemma branch_le_pair : branch A B C D ≤ A ⊔ C := inf_le_left

lemma pool_le_branch : pool A B C D ≤ branch A B C D := by
  exact le_inf (inf_le_left.trans inf_le_right) ((pool_le_pair A B C D).trans le_sup_left)

lemma branch_le_near : branch A B C D ≤ near A B C D := by
  have t : A ⊔ C ≤ A ⊔ B ⊔ C := sup_le_sup_right le_sup_left _
  exact le_inf (le_inf ((branch_le_pair A B C D).trans t) inf_le_right)
    ((branch_le_pair A B C D).trans le_sup_left)

lemma pool_le_near : pool A B C D ≤ near A B C D :=
  (pool_le_branch A B C D).trans (branch_le_near A B C D)

lemma deep_le_near : deep A B C D ≤ near A B C D := by
  have p : C ⊔ D ⊔ A = A ⊔ C ⊔ D := by ac_rfl
  exact le_inf inf_le_left ((inf_le_right.trans inf_le_left).trans p.le)

lemma near_join_pair [IsModularLattice L] :
    A ⊔ B ⊔ near A B C D = cross A B C D := by
  have h := pair_le_cross A B C D
  unfold near
  rw [inf_comm, ←sup_inf_assoc_of_le _ h]
  apply inf_eq_right.mpr
  have p : A ⊔ B ⊔ C ≤ A ⊔ B ⊔ (A ⊔ C ⊔ D) := by order
  exact inf_le_left.trans p

/-- The projection to the pair kernel has the same common part with
all deep data as with the two incident triples. -/
lemma deep_join_pair [IsModularLattice L] :
    A ⊔ B ⊔ deep A B C D = cross A B C D := by
  have h := pair_le_cross A B C D
  unfold deep
  rw [inf_comm, ←sup_inf_assoc_of_le _ h]
  apply inf_eq_right.mpr
  have p : A ⊔ B ⊔ C ≤ A ⊔ B ⊔ cross C D A B := by
    unfold cross
    order
  exact inf_le_left.trans p

lemma branch_join_pair [IsModularLattice L] :
    A ⊔ B ⊔ branch A B C D = cross A B C D := by
  unfold branch cross
  rw [←sup_inf_assoc_of_le _ le_sup_left]
  have h : A ⊔ B ⊔ (A ⊔ C) = A ⊔ B ⊔ C := by order
  rw [h]

end ExactStorage
