import Arithmetic.Rank.Profiles.NCBlockSyntax
import Arithmetic.Rank.Bounds.RankDeficit
import Arithmetic.Rank.Profiles.FiniteProfile

/-!
# Noncommutative rank realizes bounded integer optimization

All type indices in the constructed matrices are finite and independent of
the coefficient field. The construction works over fields of any universe.
-/
namespace Profile
open NCPoly Finset
noncomputable section
universe u

abbrev Cost (ι : Type) := ℕ → (ι → ℕ) → ℕ

variable {ι : Type} {a b : Cost ι}

/-- A single block matrix has this rank for every input substitution. -/
def Direct (a : Cost ι) : Prop :=
  ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (P : Matrix m n (Expr ι)),
    ∀ (K : Type u) [Field K] (N : ℕ) (X : ι → Matrix (Fin N) (Fin N) K),
      rank P X = a N (fun i ↦ (X i).rank)

/-- The cost is the minimum rank at each fixed value of the original
input variables, optimizing over independent auxiliary variables. -/
def Program (a : Cost ι) : Prop :=
  ∃ (α m n : Type) (_ : Fintype α) (_ : Fintype m) (_ : Fintype n)
    (P : Matrix m n (Expr (ι ⊕ α))),
    ∀ (K : Type u) [Field K] (N : ℕ) (X : ι → Matrix (Fin N) (Fin N) K),
      IsLeast {v | ∃ Y : α → Matrix (Fin N) (Fin N) K, v = rank P (Sum.elim X Y)}
        (a N (fun i ↦ (X i).rank))

theorem direct_zero (ι : Type) : Direct.{u} (fun _ (_ : ι → ℕ) ↦ 0) := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, singleBlock 0, ?_⟩
  intro K _ N X
  simp

theorem direct_size (ι : Type) : Direct.{u} (fun N (_ : ι → ℕ) ↦ N) := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, singleBlock 1, ?_⟩
  intro K _ N X
  simp

theorem direct_var (i : ι) : Direct.{u} (fun _ x ↦ x i) := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, singleBlock (.var i), ?_⟩
  intro K _ N X
  simp

theorem Direct.add (ha : Direct.{u} a) (hb : Direct.{u} b) :
    Direct.{u} (fun N x ↦ a N x + b N x) := by
  obtain ⟨m, n, _, _, P, hP⟩ := ha
  obtain ⟨r, s, _, _, Q, hQ⟩ := hb
  refine ⟨m ⊕ r, n ⊕ s, inferInstance, inferInstance, diagSum P Q, ?_⟩
  intro K _ N X
  rw [rank_diagSum, hP, hQ]

theorem Direct.mul (ha : Direct.{u} a) (k : ℕ) :
    Direct.{u} (fun N x ↦ k * a N x) := by
  induction k with
  | zero => simpa only [zero_mul] using (direct_zero.{u} ι)
  | succ k ih => simpa only [Nat.succ_mul] using ih.add ha

theorem direct_sum {κ : Type*} (S : Finset κ) (f : κ → Cost ι)
    (h : ∀ i, Direct.{u} (f i)) : Direct.{u} (fun N x ↦ ∑ i ∈ S, f i N x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (direct_zero.{u} ι)
  | @insert i S hi ih => simpa only [sum_insert hi] using (h i).add ih

theorem Direct.program (ha : Direct.{u} a) : Program.{u} a := by
  obtain ⟨m, n, _, _, P, hP⟩ := ha
  refine ⟨Unit, m, n, inferInstance, inferInstance, inferInstance, relabel Sum.inl P, ?_⟩
  intro K _ N X
  have he : ∀ Y : Unit → Matrix (Fin N) (Fin N) K,
      rank (relabel Sum.inl P) (Sum.elim X Y) = a N (fun i ↦ (X i).rank) :=
    fun _ ↦ (rank_relabel _ _ _).trans (hP K N X)
  exact ⟨⟨0, (he 0).symm⟩, by rintro _ ⟨Y, rfl⟩; exact (he Y).ge⟩

theorem Program.add (ha : Program.{u} a) (hb : Program.{u} b) :
    Program.{u} (fun N x ↦ a N x + b N x) := by
  obtain ⟨α, m, n, _, _, _, P, hP⟩ := ha
  obtain ⟨β, r, s, _, _, _, Q, hQ⟩ := hb
  let f : ι ⊕ α → ι ⊕ (α ⊕ β) := Sum.map id Sum.inl
  let g : ι ⊕ β → ι ⊕ (α ⊕ β) := Sum.map id Sum.inr
  refine ⟨α ⊕ β, m ⊕ r, n ⊕ s, inferInstance, inferInstance, inferInstance,
    diagSum (relabel f P) (relabel g Q), ?_⟩
  intro K _ N X
  have he (Y : α ⊕ β → Matrix (Fin N) (Fin N) K) :
      rank (diagSum (relabel f P) (relabel g Q)) (Sum.elim X Y) =
      rank P (Sum.elim X (Y ∘ Sum.inl)) + rank Q (Sum.elim X (Y ∘ Sum.inr)) := by
    rw [rank_diagSum, rank_relabel, rank_relabel]
    have hf : Sum.elim X Y ∘ f = Sum.elim X (Y ∘ Sum.inl) := by
      funext i; cases i <;> rfl
    have hg : Sum.elim X Y ∘ g = Sum.elim X (Y ∘ Sum.inr) := by
      funext i; cases i <;> rfl
    rw [hf, hg]
  constructor
  · obtain ⟨Y, hY⟩ := (hP K N X).1
    obtain ⟨Z, hZ⟩ := (hQ K N X).1
    refine ⟨Sum.elim Y Z, ?_⟩
    dsimp only
    rw [he, hY, hZ]
    rfl
  · rintro _ ⟨Y, rfl⟩
    rw [he]
    exact Nat.add_le_add ((hP K N X).2 ⟨_, rfl⟩) ((hQ K N X).2 ⟨_, rfl⟩)

theorem Program.mul (ha : Program.{u} a) (k : ℕ) :
    Program.{u} (fun N x ↦ k * a N x) := by
  induction k with
  | zero => simpa only [zero_mul] using (direct_zero.{u} ι).program
  | succ k ih => simpa only [Nat.succ_mul] using ih.add ha

theorem program_sum {κ : Type*} (S : Finset κ) (f : κ → Cost ι)
    (h : ∀ i, Program.{u} (f i)) : Program.{u} (fun N x ↦ ∑ i ∈ S, f i N x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (direct_zero.{u} ι).program
  | @insert i S hi ih => simpa only [sum_insert hi] using (h i).add ih

theorem Direct.sub (ha : Direct.{u} a) (hb : Direct.{u} b) :
    Program.{u} (fun N x ↦ a N x - b N x) := by
  obtain ⟨m, n, _, _, P, hP⟩ := ha
  obtain ⟨r, s, _, _, Q, hQ⟩ := hb
  let α := (m × r) ⊕ (s × n)
  let left : m × r → ι ⊕ α := fun x ↦ .inr (.inl x)
  let right : s × n → ι ⊕ α := fun x ↦ .inr (.inr x)
  let Z := product (product (entries left) (relabel Sum.inl Q)) (entries right)
  refine ⟨α, m, n, inferInstance, inferInstance, inferInstance, difference (relabel Sum.inl P) Z, ?_⟩
  intro K _ N X
  dsimp only
  rw [← hP K N X, ← hQ K N X]
  have hf (Y : α → Matrix (Fin N) (Fin N) K) : Sum.elim X Y ∘ Sum.inl = X := rfl
  constructor
  · obtain ⟨A, B, h⟩ := matrix_deficit_exact (expand P X) (expand Q X)
    let Y : α → Matrix (Fin N) (Fin N) K := Sum.elim (cut A) (cut B)
    refine ⟨Y, ?_⟩
    simp only [rank, expand_difference, Z, expand_product, expand_relabel, hf,
      expand_entries left A (Sum.elim X Y) rfl, expand_entries right B (Sum.elim X Y) rfl]
    exact h.symm
  · rintro _ ⟨Y, rfl⟩
    simp only [rank, expand_difference, Z, expand_product, expand_relabel, hf]
    exact matrix_deficit_lower _ _ _ _

end
end Profile
