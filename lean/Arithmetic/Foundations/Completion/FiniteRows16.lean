import Arithmetic.Foundations.Completion.Projective16

/-!
# Finite diagonal changes with arbitrary restrictions

Each coordinate has a set of allowed finite slopes. A deletion supplies
a subspace with one vertical constraint. An exchange incorporates this
subspace while ensuring that every new test uses only finite slopes.
-/

namespace FiniteRows16
open Module LinearMap Projective16
open scoped Classical
noncomputable section

variable {F E ι : Type*} [Field F] [AddCommGroup E] [Module F E]
variable (a b : ι → (E →ₗ[F] F)) (D : ι → Set F)

def atLine (i : ι) (K : Submodule F E) : Prop :=
  ∃ c ∈ D i, K ≤ line a b i (some c)

def allowed (K : Submodule F E) : Prop := ∀ i, atLine a b D i K

def missing (i : ι) (K : Submodule F E) : Prop :=
  K ≤ ker (a i) ∧ ∀ j, j ≠ i → atLine a b D j K

def state (I U : Submodule F E) : Prop :=
  I ≤ U ∧ ∀ i, I ≤ ker (a i) ⊓ ker (b i) ∨ atLine a b D i U

/-- If the old sum fits an allowed line at i, the exchange can absorb
a subspace whose only vertical coordinate is i. -/
lemma advance {I U K : Submodule F E} {i : ι}
    (valid : state a b D I U) (active : atLine a b D i U)
    (hit : missing a b D i K) :
    state a b D (I ⊓ K) (U ⊔ K) := by
  refine ⟨inf_le_left.trans (valid.1.trans le_sup_left), fun j => ?_⟩
  by_cases h : j = i
  · subst j
    obtain ⟨s,_,hs⟩ := active
    exact Or.inl ((inf_le_inf (valid.1.trans hs) hit.1).trans
      (different a b i (some s) none (by simp)))
  rcases valid.2 j with zero | ⟨s,ds,hs⟩
  · exact Or.inl (inf_le_left.trans zero)
  obtain ⟨t,_,ht⟩ := hit.2 j h
  by_cases e : s = t
  · subst t
    exact Or.inr ⟨s,ds,sup_le hs ht⟩
  exact Or.inl ((inf_le_inf (valid.1.trans hs) ht).trans
    (different a b j (some s) (some t) (mt Option.some.inj e)))

lemma splice {I U K : Submodule F E} {i : ι}
    (valid : state a b D I U) (active : atLine a b D i U)
    (hit : missing a b D i K) :
    allowed a b D (I ⊔ (U ⊓ K)) := by
  intro j
  by_cases fits : atLine a b D j U
  · obtain ⟨s,ds,hs⟩ := fits
    exact ⟨s,ds,sup_le (valid.1.trans hs) (inf_le_left.trans hs)⟩
  have ne : j ≠ i := fun e => fits (e.symm ▸ active)
  obtain ⟨t,dt,ht⟩ := hit.2 j ne
  have zero := (valid.2 j).resolve_right fits
  exact ⟨t,dt,sup_le (zero.trans (zero_line a b j (some t))) (inf_le_right.trans ht)⟩

variable [FiniteDimensional F E]

/-- The exchange loses no dimension. It gains a unit whenever all
allowed subspaces are strictly smaller than the deletion witness. -/
lemma gain {I U K : Submodule F E} {i : ι} {d : ℕ}
    (valid : state a b D I U) (active : atLine a b D i U)
    (hit : missing a b D i K)
    (bounds : ∀ T, allowed a b D T → finrank F T + d ≤ finrank F K) :
    finrank F I + finrank F U + d ≤
      finrank F ↥(I ⊓ K) + finrank F ↥(U ⊔ K) := by
  have h₁ := bounds _ (splice a b D valid active hit)
  have h₂ := I.finrank_sup_add_finrank_inf_eq (U ⊓ K)
  rw [← inf_assoc,inf_eq_left.mpr valid.1] at h₂
  have h₃ := U.finrank_sup_add_finrank_inf_eq K
  omega

/-- The cost of cutting by the equation b = 0 is at most one. -/
lemma cut (f : E →ₗ[F] F) (U : Submodule F E) :
    finrank F U ≤ finrank F ↥(U ⊓ ker f) + 1 := by
  have eq := f.finrank_range_add_finrank_ker
  have le := (range f).finrank_le
  rw [Module.finrank_self] at le
  have mod := U.finrank_sup_add_finrank_inf_eq (ker f)
  have top := (U ⊔ ker f).finrank_le
  omega

/-- Start at an optimum if there is one as large as the guaranteed
deletion dimension M. Otherwise one cut followed by a strict gain
already gives a sum of dimensions of at least 2M. -/
lemma start [Nonempty ι] {M : ℕ} (big : 2 ≤ M)
    (sep : ∀ x, (∀ i, a i x = 0) → x = 0)
    (bound : ∀ T, allowed a b D T → finrank F T ≤ M)
    (omissions : ∀ i : ι, ∃ K, missing a b D i K ∧ M ≤ finrank F K) :
    ∃ I U, state a b D I U ∧ 2*M ≤ finrank F I + finrank F U := by
  by_cases h : ∃ T, allowed a b D T ∧ finrank F T = M
  · obtain ⟨T,ht,eq⟩ := h
    exact ⟨T,T,⟨le_rfl,fun i => Or.inr (ht i)⟩,by omega⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨U,hu,dimU⟩ := omissions i
  let I := U ⊓ ker (b i)
  have valid : state a b D I U := by
    refine ⟨inf_le_left,fun j => ?_⟩
    by_cases e : j = i
    · subst j
      exact Or.inl (inf_le_inf hu.1 le_rfl)
    exact Or.inr (hu.2 j e)
  have dimI : finrank F U ≤ finrank F I + 1 := cut (b i) U
  have active : ∃ j, atLine a b D j U := by
    by_contra! nope
    have bot : I = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      exact (Submodule.mem_bot F).mpr (sep x (fun j =>
        mem_ker.mp (((valid.2 j).resolve_right (nope j)) hx).1))
    have z := Submodule.finrank_eq_zero.mpr bot
    omega
  obtain ⟨j,hj⟩ := active
  obtain ⟨K,hk,dimK⟩ := omissions j
  have strict (T) (ht : allowed a b D T) : finrank F T + 1 ≤ finrank F K := by
    have ne : finrank F T ≠ M := fun e => h ⟨T,ht,e⟩
    have hi := bound T ht
    omega
  have improve := gain a b D valid hj hk strict
  exact ⟨_,_,advance a b D valid hj hk,by omega⟩

lemma process [Nonempty ι] {M : ℕ} (big : 2 ≤ M)
    (sep : ∀ x, (∀ i, a i x = 0) → x = 0)
    (bound : ∀ T, allowed a b D T → finrank F T ≤ M)
    (omissions : ∀ i : ι, ∃ K, missing a b D i K ∧ M ≤ finrank F K)
    (S : Finset ι) :
    ∃ I U, state a b D I U ∧ (∀ i ∈ S, I ≤ ker (a i)) ∧
      2*M ≤ finrank F I + finrank F U := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨I,U,h,dim⟩ := start a b D big sep bound omissions
    exact ⟨I,U,h,by simp,dim⟩
  | @insert i S _ ih =>
    obtain ⟨I,U,valid,zero,dim⟩ := ih
    rcases valid.2 i with already | active
    · refine ⟨I,U,valid,?_,dim⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact already.trans inf_le_left
      exact zero j hj
    obtain ⟨K,hk,dimK⟩ := omissions i
    have le (T) (ht : allowed a b D T) : finrank F T + 0 ≤ finrank F K :=
      (bound T ht).trans dimK
    refine ⟨_,_,advance a b D valid active hk,?_,dim.trans (gain a b D valid active hk le)⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact inf_le_right.trans hk.1
    exact inf_le_left.trans (zero j hj)

theorem finite_bound [Fintype ι] [Nonempty ι] {M : ℕ} (big : 2 ≤ M)
    (sep : ∀ x, (∀ i, a i x = 0) → x = 0)
    (bound : ∀ T, allowed a b D T → finrank F T ≤ M)
    (omissions : ∀ i : ι, ∃ K, missing a b D i K ∧ M ≤ finrank F K) :
    2*M ≤ finrank F E := by
  obtain ⟨I,U,_,zero,dim⟩ := process a b D big sep bound omissions Finset.univ
  have bot : I = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact (Submodule.mem_bot F).mpr (sep x (fun j =>
      mem_ker.mp (zero j (Finset.mem_univ j) hx)))
  rw [bot,finrank_bot,zero_add] at dim
  exact dim.trans U.finrank_le

section Matrix

open Matrix
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- A finite change d is permitted if d i lies in the corresponding set. -/
def fits (A : Matrix ι ι F) (S : ι → Set F) (m : ℕ) : Prop :=
  ∃ d : ι → F, (∀ i, d i ∈ S i) ∧ (A + diagonal d).rank ≤ m

def slopes (S : ι → Set F) (i : ι) : Set F := { c | -c ∈ S i }

omit [Fintype ι] in
lemma equality (A : Matrix ι ι F) (d : ι → F) :
    rows A (fun i => some (-d i)) = A + diagonal d := by
  ext i j
  by_cases e : i = j <;> simp [rows,e]

/-- The space from a solution on the deletion has one vertical line. -/
lemma omission (A : Matrix ι ι F) (S : ι → Set F) (m : ℕ) (i : ι)
    (deleted : fits (erase A i) (S ∘ Subtype.val) m) :
    ∃ K, missing Projective16.read (image A) (slopes S) i K ∧
      Fintype.card ι - (m+1) ≤ finrank F K := by
  obtain ⟨d,hd,hr⟩ := deleted
  let t : Rest i → Option F := fun j => some (-d j)
  let H := rows A (extend i t)
  refine ⟨ker H.mulVecLin,⟨?_,?_⟩,?_⟩
  · intro x hx
    have e := (kernel_lines A (extend i t) x).mp hx i
    rw [show extend i t i = none by simp [extend]] at e
    exact e
  · intro j ne
    let u : Rest i := ⟨j,ne⟩
    refine ⟨-d u, ?_, ?_⟩
    · change - -d u ∈ S j
      rw [neg_neg]
      exact hd u
    intro x hx
    have e := (kernel_lines A (extend i t) x).mp hx j
    rw [show extend i t j = some (-d u) by simp [extend,ne,t,u]] at e
    exact e
  · have sz : H.rank ≤ m+1 := by
      apply (erase_bound A i t).trans
      unfold t
      rw [equality]
      exact Nat.add_le_add_right hr 1
    have eq := rank_nullity H
    omega

theorem minimal_bound (A : Matrix ι ι F) (S : ι → Set F) (m : ℕ)
    (failure : ¬fits A S m)
    (deleted : ∀ i, fits (erase A i) (S ∘ Subtype.val) m) :
    Fintype.card ι ≤ 2*m+2 := by
  by_contra! large
  have h : 0 < Fintype.card ι := by omega
  letI : Nonempty ι := Fintype.card_pos_iff.mp h
  let M := Fintype.card ι - (m+1)
  have big : 2 ≤ M := by unfold M; omega
  have upper : ∀ T, allowed Projective16.read (image A) (slopes S) T → finrank F T ≤ M := by
    intro T ht
    unfold allowed atLine at ht
    choose c hc incl using ht
    let d := fun i => -c i
    have contained : T ≤ ker (A + diagonal d).mulVecLin := by
      rw [← equality]
      intro x hx
      apply (kernel_lines _ _ _).mpr
      intro i
      simp only [d,neg_neg]
      exact incl i hx
    have bound := Submodule.finrank_mono contained
    have bad : m < (A + diagonal d).rank :=
      lt_of_not_ge (fun le => failure ⟨d,hc,le⟩)
    have eq := rank_nullity (A + diagonal d)
    unfold M
    omega
  have sep : ∀ x : ι → F, (∀ i, Projective16.read i x = 0) → x = 0 := by
    intro x hx
    exact funext (fun i => hx i)
  have bound := finite_bound (F := F) (E := ι → F) (ι := ι) (M := M)
    Projective16.read (image A) (slopes S) big sep upper (fun i => omission A S m i (deleted i))
  rw [Module.finrank_pi] at bound
  unfold M at bound
  omega

omit [Fintype ι] in
lemma restrict_diag {κ : Type*} [DecidableEq κ] (A : Matrix ι ι F)
    (d : ι → F) (f : κ → ι) (inj : Function.Injective f) :
    A.submatrix f f + diagonal (d ∘ f) = (A + diagonal d).submatrix f f := by
  ext i j
  simp [diagonal_apply,inj.eq_iff]

theorem small_witness (A : Matrix ι ι F) (S : ι → Set F) (m : ℕ)
    (failure : ¬fits A S m) :
    ∃ n ≤ 2*m+2, ∃ f : Fin n → ι, Function.Injective f ∧
      ¬fits (A.submatrix f f) (S ∘ f) m := by
  generalize hcard : Fintype.card ι = N
  induction N using Nat.strong_induction_on generalizing ι with
  | h N ih =>
    by_cases small : Fintype.card ι ≤ 2*m+2
    · let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, small, e, e.injective, ?_⟩
      rintro ⟨d,hd,hr⟩
      apply failure
      refine ⟨d ∘ e.symm,?_,?_⟩
      · intro i
        simpa using hd (e.symm i)
      have h := restrict_diag A (d ∘ e.symm) e e.injective
      have eq : (d ∘ e.symm) ∘ e = d := by funext i; simp
      rw [eq] at h
      rw [h,Matrix.rank_submatrix] at hr
      exact hr
    have miss : ¬∀ i, fits (erase A i) (S ∘ Subtype.val) m :=
      fun h => small (minimal_bound A S m failure h)
    push_neg at miss
    obtain ⟨i,h⟩ := miss
    have sz : Fintype.card (Rest i) < N := by
      have c := Fintype.card_subtype_compl (fun j => j = i)
      rw [Fintype.card_subtype_eq] at c
      have card : Fintype.card (Rest i) = Fintype.card ι - 1 := c
      omega
    obtain ⟨n,bound,f,inj,bad⟩ := ih _ sz (erase A i) (S ∘ Subtype.val) h rfl
    exact ⟨n,bound,Subtype.val ∘ f,Subtype.val_injective.comp inj,bad⟩

/-- The principal test for diagonal rank minimization over any field.
A may be nonsymmetric. The sets of allowed changes are arbitrary. -/
theorem principal_test (A : Matrix ι ι F) (S : ι → Set F) (m : ℕ) :
    fits A S m ↔
    ∀ n ≤ 2*m+2, ∀ f : Fin n → ι, Function.Injective f →
      fits (A.submatrix f f) (S ∘ f) m := by
  constructor
  · rintro ⟨d,hd,hr⟩ n _ f inj
    refine ⟨d ∘ f,fun i => hd (f i),?_⟩
    rw [restrict_diag A d f inj]
    exact (rank_restrict _ _).trans hr
  · intro h
    by_contra miss
    obtain ⟨n,bound,f,inj,bad⟩ := small_witness A S m miss
    exact bad (h n bound f inj)

end Matrix
end
end FiniteRows16
