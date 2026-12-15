import Arithmetic.Readers.StorageLP

/-!
Finite linear banks yield feasible rows of the single-copy LP.
Use a common contraction of each stored kernel from a block of length N
to one copy. This avoids needing to know the final users of a column.
-/
noncomputable section
open Module
open scoped Classical
namespace ExactStorage

variable {K V C : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]

lemma one_form_bound (f : V →ₗ[K] K) (G : Submodule K V) :
    rd G ≤ rd (G ⊓ LinearMap.ker f) + 1 := by
  have m := rd_modular G (LinearMap.ker f)
  have i : rd (G ⊔ LinearMap.ker f) ≤ dimV K V :=
    (rd_mono le_top).trans_eq (rd_top K V)
  have r := Submodule.finrank_le (LinearMap.range f)
  rw [finrank_self] at r
  have k : dimV K V ≤ rd (LinearMap.ker f) + 1 := by
    unfold dimV rd
    exact_mod_cast (show finrank K V ≤ finrank K (LinearMap.ker f) + 1 by
      have p := f.finrank_range_add_finrank_ker
      omega)
  linarith only [m,i,k]

lemma rank_measurements (F : C → V →ₗ[K] K) (T : Finset C) {A G : Submodule K V}
    (enough : ∀ x ∈ G, (∀ c ∈ T, F c x = 0) → x ∈ A) :
    rd G - rd A ≤ (T.card : ℝ) := by
  induction T using Finset.induction_on generalizing G with
  | empty =>
    have p : G ≤ A := fun x hx => enough x hx (by simp)
    simpa using sub_nonpos.mpr (rd_mono p)
  | @insert c T hn ih =>
    have d : ∀ x ∈ G ⊓ LinearMap.ker (F c), (∀ i ∈ T, F i x = 0) → x ∈ A := by
      intro x hx h
      apply enough x hx.1
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | ht
      · exact hx.2
      · exact h i ht
    rw [Finset.card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    linarith only [ih d,one_form_bound (F c) G]

omit [FiniteDimensional K V] in
lemma weight_one [Fintype C] (U : C → Prop) :
    lpWeight (fun _ => 1) U = ((Finset.univ.filter U).card : ℝ) := by
  rw [lpWeight_filter]
  simp

lemma row_of_measurements [Fintype C] (F : C → V →ₗ[K] K) (U : C → Prop)
    (A : Submodule K V) (inc : ∀ c, U c → A ≤ LinearMap.ker (F c))
    (budget : (Finset.univ.filter U).card + finrank K A ≤ finrank K V)
    (enough : ∀ x, (∀ c, U c → F c x = 0) → x ∈ A) :
    LPRow (fun _ => 1) U (fun c => LinearMap.ker (F c)) A := by
  refine ⟨inc,?_,?_⟩
  · rw [weight_one]
    apply le_antisymm
    · rw [le_sub_iff_add_le,rd,dimV]
      exact_mod_cast budget
    · rw [←rd_top]
      exact rank_measurements F _ (fun x _ h => enough x
        (fun c hc => h c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)))
  · intro G
    rw [weight_one]
    apply rank_measurements F
    intro x hx h
    apply enough x
    intro c hc
    by_cases p : G ≤ LinearMap.ker (F c)
    · exact p hx
    · exact h c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,p⟩)

lemma Detect.lpRow {S : Bank K V} {A : Submodule K V} (h : Detect S ⊤ A) :
    ∃ U : ↥S → Prop, LPRow (fun _ => 1) U (fun c => LinearMap.ker c.val) A := by
  have enough : ∀ x ∈ (⊤ : Submodule K V), x ∉ A →
      ∃ f : V →ₗ[K] K, f ∈ S ∧ A ≤ LinearMap.ker f ∧ f x ≠ 0 := by
    intro x hx hn
    by_contra e
    exact hn (h x hx (fun f hf hv => by
      by_contra hf'
      exact e ⟨f,hf,hv,hf'⟩))
  obtain ⟨T,ct,all,det⟩ := extract_forms (fun f => f ∈ S) le_top enough _ le_rfl
  rw [finrank_top] at ct
  let U := fun c : ↥S => c.val ∈ T
  letI : DecidablePred U := fun c => Classical.propDecidable (U c)
  refine ⟨U,row_of_measurements (fun c : ↥S => c.val) U A (fun c hc => (all _ hc).2) ?_ ?_⟩
  · refine (Nat.add_le_add_right ?_ _).trans ct
    exact Finset.card_le_card_of_injOn Subtype.val (fun c hc => (Finset.mem_filter.mp hc).2)
        (fun _ _ _ _ eq => Subtype.ext eq)
  · intro x H
    exact det x Submodule.mem_top (fun f hf => H ⟨f,(all f hf).1⟩ hf)

omit [FiniteDimensional K V] in
lemma lpWeight_scale [Fintype C] (w : C → ℝ) (U : C → Prop) (t : ℝ) :
    lpWeight (fun c => w c / t) U = lpWeight w U / t := by
  simp only [lpWeight_filter,div_eq_mul_inv,Finset.sum_mul]

lemma LPRow.contract [Fintype C] {N : ℕ} {A : Submodule K V} {w : C → ℝ}
    {U : C → Prop} {X : C → Submodule K (Fin N → V)}
    (r : LPRow w U X (block N A)) (n : 0 < N) :
    LPRow (fun c => w c / N) U (fun c => contraction (X c)) A := by
  have hn : (0:ℝ) < N := by exact_mod_cast n
  refine ⟨fun c hc => (block_gc N A _).mp (r.included c hc),?_,?_⟩
  · rw [lpWeight_scale,r.demand,rd_block,dim_block,←mul_sub]
    exact mul_div_cancel_left₀ _ hn.ne'
  · intro G
    have need : lpNeed U (fun c => contraction (X c)) G = lpNeed U X (block N G) := by
      ext c
      rw [lpNeed,lpNeed,block_gc N G (X c)]
    rw [need,lpWeight_scale,le_div_iff₀ hn,mul_comm,mul_sub,←rd_block,←rd_block]
    exact r.quota _

end ExactStorage
end
