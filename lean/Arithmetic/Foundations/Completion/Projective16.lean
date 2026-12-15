import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordinate lines and a bound on minimal failures

A vector x determines one pair (aᵢ x,bᵢ x) at each coordinate. A subspace
is admissible if each such pair stays on one line as x ranges over the
subspace. The symbol 'none' denotes the vertical line. All arguments
apply over an arbitrary field and require no symmetry hypothesis.
-/

namespace Projective16
open Module LinearMap
open scoped Classical
noncomputable section

variable {F E ι : Type*} [Field F] [AddCommGroup E] [Module F E]
variable (a b : ι → (E →ₗ[F] F))

def line (i : ι) : Option F → Submodule F E
  | none => LinearMap.ker (a i)
  | some c => LinearMap.ker (b i - c • a i)

def admits (K : Submodule F E) : Prop :=
  ∀ i, ∃ c, K ≤ line a b i c

/-- The intersection of distinct lines forces both entries to vanish. -/
lemma different (i : ι) (s t : Option F) (ne : s ≠ t) :
    line a b i s ⊓ line a b i t ≤ ker (a i) ⊓ ker (b i) := by
  intro x hx
  cases s <;> cases t
  · exact (ne rfl).elim
  · simp only [line, Submodule.mem_inf, mem_ker, sub_apply, smul_apply,
      smul_eq_mul, sub_eq_zero] at hx
    exact ⟨hx.1, mem_ker.mpr (by rw [hx.2, hx.1, mul_zero])⟩
  · simp only [line, Submodule.mem_inf, mem_ker, sub_apply, smul_apply,
      smul_eq_mul, sub_eq_zero] at hx
    exact ⟨hx.2, mem_ker.mpr (by rw [hx.1, hx.2, mul_zero])⟩
  · rename_i s t
    simp only [line, Submodule.mem_inf, mem_ker, sub_apply, smul_apply,
      smul_eq_mul, sub_eq_zero] at hx
    have e : (s-t) * a i x = 0 := by rw [sub_mul, ← hx.1, ← hx.2, sub_self]
    have h : a i x = 0 := (mul_eq_zero.mp e).resolve_left
      (sub_ne_zero.mpr fun hst => ne (congrArg some hst))
    exact ⟨mem_ker.mpr h, mem_ker.mpr (by rw [hx.1, h, mul_zero])⟩

lemma zero_line (i : ι) (t : Option F) :
    ker (a i) ⊓ ker (b i) ≤ line a b i t := by
  intro x hx
  cases t
  · exact hx.1
  · simp only [line, mem_ker, sub_apply, smul_apply, mem_ker.mp hx.1,
      mem_ker.mp hx.2, smul_zero, sub_zero]

/-- In each coordinate the intersection vanishes or the sum fits one line. -/
def invariant (I U : Submodule F E) : Prop :=
  I ≤ U ∧ ∀ i, I ≤ ker (a i) ⊓ ker (b i) ∨ ∃ t, U ≤ line a b i t

lemma advance {I U K : Submodule F E}
    (old : invariant a b I U) (ok : admits a b K) :
    invariant a b (I ⊓ K) (U ⊔ K) := by
  refine ⟨inf_le_left.trans (old.1.trans le_sup_left), fun i => ?_⟩
  rcases old.2 i with h | ⟨s,hs⟩
  · exact Or.inl (inf_le_left.trans h)
  obtain ⟨t,ht⟩ := ok i
  by_cases e : s = t
  · subst s
    exact Or.inr ⟨t,sup_le hs ht⟩
  exact Or.inl ((inf_le_inf (old.1.trans hs) ht).trans (different a b i s t e))

lemma exchange {I U K : Submodule F E}
    (old : invariant a b I U) (ok : admits a b K) :
    admits a b (I ⊔ (U ⊓ K)) := by
  intro i
  rcases old.2 i with h | ⟨s,hs⟩
  · obtain ⟨t,ht⟩ := ok i
    exact ⟨t,sup_le (h.trans (zero_line a b i t)) (inf_le_right.trans ht)⟩
  exact ⟨s,sup_le (old.1.trans hs) (inf_le_left.trans hs)⟩

variable [FiniteDimensional F E]

/-- At an optimum the sum of the two dimensions cannot decrease. -/
lemma gain {I U K : Submodule F E}
    (old : invariant a b I U) (ok : admits a b K)
    (best : ∀ T, admits a b T → finrank F T ≤ finrank F K) :
    finrank F I + finrank F U ≤ finrank F ↥(I ⊓ K) + finrank F ↥(U ⊔ K) := by
  have h₁ := best _ (exchange a b old ok)
  have h₂ := I.finrank_sup_add_finrank_inf_eq (U ⊓ K)
  rw [← inf_assoc, inf_eq_left.mpr old.1] at h₂
  have h₃ := U.finrank_sup_add_finrank_inf_eq K
  omega

/-- Add one optimum for each requested vertical line. -/
lemma accumulate {M : ℕ}
    (bound : ∀ T, admits a b T → finrank F T ≤ M)
    (initial : ∃ K, admits a b K ∧ finrank F K = M)
    (witness : ∀ i, ∃ K, admits a b K ∧ finrank F K = M ∧ K ≤ ker (a i))
    (S : Finset ι) :
    ∃ I U, invariant a b I U ∧ (∀ i ∈ S, I ≤ ker (a i)) ∧
      2*M ≤ finrank F I + finrank F U := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨K,hk,dim⟩ := initial
    exact ⟨K,K,⟨le_rfl,fun i => Or.inr (hk i)⟩,by simp, by omega⟩
  | @insert i S _ ih =>
    obtain ⟨I,U,old,zero,dim⟩ := ih
    obtain ⟨K,ok,eq,h⟩ := witness i
    refine ⟨_,_,advance a b old ok, ?_, dim.trans (gain a b old ok ?_)⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact inf_le_right.trans h
      · exact inf_le_left.trans (zero _ hj)
    · intro T ht
      rw [eq]
      exact bound T ht

theorem double_bound [Fintype ι] [Nonempty ι] {M : ℕ}
    (separate : ∀ x, (∀ i, a i x = 0) → x = 0)
    (bound : ∀ T, admits a b T → finrank F T ≤ M)
    (witness : ∀ i, ∃ K, admits a b K ∧ finrank F K = M ∧ K ≤ ker (a i)) :
    2*M ≤ finrank F E := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨K,hk,eq,_⟩ := witness i
  obtain ⟨I,U,_,zero,dim⟩ := accumulate a b bound ⟨K,hk,eq⟩ witness Finset.univ
  have bot : I = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact (Submodule.mem_bot F).mpr (separate x (fun j =>
      mem_ker.mp (zero j (Finset.mem_univ j) hx)))
  rw [bot, finrank_bot, zero_add] at dim
  exact dim.trans U.finrank_le


section Matrix
open Matrix

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- A finite choice changes just the diagonal entry. An infinite choice
replaces the row by the corresponding row of the identity. -/
def rows (A : Matrix ι ι F) (t : ι → Option F) : Matrix ι ι F := Matrix.of fun i j =>
  match t i with
  | none => if i = j then 1 else 0
  | some c => A i j - if i = j then c else 0

def read (i : ι) : (ι → F) →ₗ[F] F := LinearMap.proj i

def image (A : Matrix ι ι F) (i : ι) := (read i).comp A.mulVecLin

lemma row_line (A : Matrix ι ι F) (t : ι → Option F) (x : ι → F) (i : ι) :
    ((rows A t) *ᵥ x) i = 0 ↔ x ∈ line read (image A) i (t i) := by
  cases h : t i <;>
    simp [rows, h, Matrix.mulVec, dotProduct, line, image, read, ite_mul,
      sub_mul, Finset.sum_sub_distrib]

lemma kernel_lines (A : Matrix ι ι F) (t : ι → Option F) (x : ι → F) :
    x ∈ ker (rows A t).mulVecLin ↔ ∀ i, x ∈ line read (image A) i (t i) := by
  simp only [mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply, row_line]

omit [DecidableEq ι] in
lemma rank_nullity (A : Matrix ι ι F) :
    A.rank + finrank F (ker A.mulVecLin) = Fintype.card ι := by
  simpa only [Module.finrank_pi] using A.mulVecLin.finrank_range_add_finrank_ker

/-- A threshold obstruction with a vertical optimum on every coordinate
has at most 2m+2 coordinates. -/
theorem vertical_bound (A : Matrix ι ι F) (m : ℕ)
    (failure : ∀ t, m < (rows A t).rank)
    (omission : ∀ i : ι, ∃ t : ι → Option F, t i = none ∧ (rows A t).rank ≤ m+1) :
    Fintype.card ι ≤ 2*m+2 := by
  by_cases h : 0 < Fintype.card ι
  · letI : Nonempty ι := Fintype.card_pos_iff.mp h
    let M := Fintype.card ι - (m+1)
    have upper : ∀ T, admits read (image A) T → finrank F T ≤ M := by
      intro T ht
      choose t ht' using ht
      have incl : T ≤ ker (rows A t).mulVecLin := by
        intro x hx
        exact (kernel_lines A t x).mpr (fun i => ht' i hx)
      have := Submodule.finrank_mono incl
      have e := rank_nullity (rows A t)
      have hf := failure t
      unfold M
      omega
    have hits : ∀ i, ∃ K, admits read (image A) K ∧ finrank F K = M ∧ K ≤ ker (read i) := by
      intro i
      obtain ⟨t,hi,hr⟩ := omission i
      refine ⟨ker (rows A t).mulVecLin, ?_, ?_, ?_⟩
      · exact fun j => ⟨t j, fun x hx => (kernel_lines A t x).mp hx j⟩
      · have e := rank_nullity (rows A t)
        have hf := failure t
        unfold M
        omega
      · intro x hx
        have e := (kernel_lines A t x).mp hx i
        rw [hi] at e
        exact e
    have sep : ∀ x : ι → F, (∀ i, read i x = 0) → x = 0 := by
      intro x hx
      exact funext (fun i => hx i)
    have eq := double_bound (F := F) (E := ι → F) (ι := ι) (M := M) read (image A) sep upper hits
    rw [Module.finrank_pi] at eq
    unfold M at eq
    omega
  · omega

abbrev Rest (i : ι) := { j : ι // j ≠ i }

def erase (A : Matrix ι ι F) (i : ι) : Matrix (Rest i) (Rest i) F :=
  A.submatrix Subtype.val Subtype.val

def extend (i : ι) (t : Rest i → Option F) (j : ι) : Option F :=
  if h : j ≠ i then t ⟨j,h⟩ else none

def pad (i : ι) : (Rest i → F) →ₗ[F] (ι → F) where
  toFun x j := if h : j ≠ i then x ⟨j,h⟩ else 0
  map_add' x y := by
    funext j
    by_cases h : j = i <;> simp [h]
  map_smul' c x := by
    funext j
    by_cases h : j = i <;> simp [h]

omit [Fintype ι] in
lemma pad_injective (i : ι) : Function.Injective (pad (F := F) i) := by
  intro x y h
  funext j
  simpa [pad,j.property] using congrFun h j.val

lemma ker_pad (A : Matrix ι ι F) (i : ι) (t : Rest i → Option F)
    (x : Rest i → F) (hx : x ∈ ker (rows (erase A i) t).mulVecLin) :
    pad i x ∈ ker (rows A (extend i t)).mulVecLin := by
  apply (kernel_lines _ _ _).mpr
  intro j
  by_cases h : j ≠ i
  · have im : image A j (pad i x) = image (erase A i) ⟨j,h⟩ x := by
      change (∑ k, A j k * (pad i x) k) = ∑ k : Rest i, A j k.val * x k
      let f := fun k => A j k * (pad i x) k
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)]
      have e : ∑ k ∈ Finset.univ.erase i, f k = ∑ k : Rest i, f k.val :=
        Finset.sum_subtype _ (fun k => by simp) f
      rw [e]
      simp [f,pad]
      apply Finset.sum_congr rfl
      intro k _
      simp [k.property]
    have old := (kernel_lines _ _ _).mp hx ⟨j,h⟩
    have p : read j (pad i x) = read (⟨j,h⟩ : Rest i) x := by simp [read,pad,h]
    rw [show extend i t j = t ⟨j,h⟩ by simp [extend,h]]
    cases ht : t ⟨j,h⟩ <;>
      simpa only [ht, line, mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, im, p] using old
  · simp [extend,h,line,read,pad]

/-- An omitted coordinate costs at most one rank unit. -/
lemma erase_bound (A : Matrix ι ι F) (i : ι) (t : Rest i → Option F) :
    (rows A (extend i t)).rank ≤ (rows (erase A i) t).rank + 1 := by
  let U := ker (rows (erase A i) t).mulVecLin
  let V := ker (rows A (extend i t)).mulVecLin
  let f := ((pad i).domRestrict U).codRestrict V (fun x => ker_pad A i t x.val x.property)
  have inj : Function.Injective f := by
    intro x y e
    exact Subtype.ext (pad_injective i (congrArg Subtype.val e))
  have le := LinearMap.finrank_le_finrank_of_injective (f := f) inj
  change finrank F U ≤ finrank F V at le
  have c : Fintype.card (Rest i) = Fintype.card ι - 1 := by
    have c := Fintype.card_subtype_compl (fun j => j = i)
    rw [Fintype.card_subtype_eq] at c
    exact c
  have l : (rows (erase A i) t).rank + finrank F U = Fintype.card (Rest i) :=
    rank_nullity _
  have r : (rows A (extend i t)).rank + finrank F V = Fintype.card ι :=
    rank_nullity _
  omega

/-- Principal-minimal obstructions to projective diagonal completion. -/
theorem minimal_bound (A : Matrix ι ι F) (m : ℕ)
    (failure : ∀ t, m < (rows A t).rank)
    (deletions : ∀ i, ∃ t, (rows (erase A i) t).rank ≤ m) :
    Fintype.card ι ≤ 2*m+2 := by
  apply vertical_bound A m failure
  intro i
  obtain ⟨t,ht⟩ := deletions i
  exact ⟨extend i t, by simp [extend], (erase_bound A i t).trans (Nat.add_le_add_right ht 1)⟩

omit [Fintype ι] in
lemma restrict_rows {κ : Type*} [DecidableEq κ] (A : Matrix ι ι F)
    (t : ι → Option F) (f : κ → ι) (inj : Function.Injective f) :
    rows (A.submatrix f f) (t ∘ f) = (rows A t).submatrix f f := by
  ext i j
  cases h : t (f i) <;> simp [rows,h,inj.eq_iff]

omit [DecidableEq ι] in
lemma rank_restrict {κ : Type*} [Fintype κ] (A : Matrix ι ι F) (f : κ → ι) :
    (A.submatrix f f).rank ≤ A.rank := by
  let I := Equiv.refl ι
  let J := Equiv.refl κ
  have one := Matrix.rank_submatrix_le f I A
  have two := Matrix.rank_submatrix_le f J (A.submatrix f I)ᵀ
  rw [Matrix.rank_transpose] at two
  have eq : ((A.submatrix f I)ᵀ).submatrix f J = (A.submatrix f f)ᵀ := rfl
  rw [eq, Matrix.rank_transpose] at two
  exact two.trans one

/-- Any failed projective completion fails already on a principal submatrix
of order at most 2m+2. -/
theorem small_witness (A : Matrix ι ι F) (m : ℕ)
    (failure : ∀ t, m < (rows A t).rank) :
    ∃ n ≤ 2*m+2, ∃ f : Fin n → ι, Function.Injective f ∧
      ∀ t, m < (rows (A.submatrix f f) t).rank := by
  generalize hcard : Fintype.card ι = N
  induction N using Nat.strong_induction_on generalizing ι with
  | h N ih =>
    by_cases small : Fintype.card ι ≤ 2*m+2
    · let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, small, e, e.injective, ?_⟩
      intro t
      have h := restrict_rows A (t ∘ e.symm) e e.injective
      have eq : (t ∘ e.symm) ∘ e = t := by funext i; simp
      rw [eq] at h
      rw [h, Matrix.rank_submatrix]
      exact failure _
    have miss : ¬∀ i, ∃ t, (rows (erase A i) t).rank ≤ m :=
      fun h => small (minimal_bound A m failure h)
    push_neg at miss
    obtain ⟨i,h⟩ := miss
    have sz : Fintype.card (Rest i) < N := by
      have c := Fintype.card_subtype_compl (fun j => j = i)
      rw [Fintype.card_subtype_eq] at c
      have card : Fintype.card (Rest i) = Fintype.card ι - 1 := c
      omega
    obtain ⟨n,bound,f,inj,bad⟩ := ih _ sz (erase A i) h rfl
    exact ⟨n,bound,Subtype.val ∘ f,Subtype.val_injective.comp inj,bad⟩

/-- Principal test for projective diagonal completion of an arbitrary
square matrix. The passage from this rank problem to the Zariski closure
of the factor model is a separate argument in the paper. -/
theorem principal_test (A : Matrix ι ι F) (m : ℕ) :
    (∃ t, (rows A t).rank ≤ m) ↔
    ∀ n ≤ 2*m+2, ∀ f : Fin n → ι, Function.Injective f →
      ∃ t, (rows (A.submatrix f f) t).rank ≤ m := by
  constructor
  · rintro ⟨t,ht⟩ n _ f inj
    refine ⟨t ∘ f, ?_⟩
    rw [restrict_rows A t f inj]
    exact (rank_restrict _ _).trans ht
  · intro h
    by_contra miss
    push_neg at miss
    obtain ⟨n,bound,f,inj,bad⟩ := small_witness A m miss
    obtain ⟨t,ht⟩ := h n bound f inj
    exact (not_lt_of_ge ht) (bad t)

end Matrix
end
end Projective16
