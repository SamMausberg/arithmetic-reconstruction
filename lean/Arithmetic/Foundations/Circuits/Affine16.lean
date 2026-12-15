import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field

/-!
# The first successful polynomial test

A finite-field affine restriction bound from “How much independence
does a sunflower need?”. For a uniform seed y, let p_i be the
probability that y has been labelled i. Only points where i is the first
successful test may be labelled i. If nonvanishing of a polynomial
function of total degree at most u specifies success at each index,
then for N = |K|^d

    ∑ i, (N p_i) / (1 + (N-1) p_i) ≤ (d+u).choose u.

Polynomial functions are defined as the span of coordinate monomials
of degree at most u. Using exactly u factors with an extra coordinate
equal to one gives the dimension estimate by stars and bars.
-/


namespace Affine16
open Finset
noncomputable section Degree
variable {ι η I K : Type*} [Field K]

/-- Optional coordinates include the constant one, so using exactly
u factors represents all monomials of total degree at most u. -/
def coord (i : Option ι) (x : ι → K) : K := i.elim 1 x

def mono {u : ℕ} (m : Sym (Option ι) u) (x : ι → K) : K :=
  (m.val.map fun i => coord i x).prod

def polys (ι K : Type*) [Field K] (u : ℕ) : Submodule K ((ι → K) → K) :=
  Submodule.span K (Set.range (mono (ι:=ι) (K:=K) (u:=u)))

theorem mono_cons (i : Option ι) {u : ℕ} (m : Sym (Option ι) u) :
    mono (K:=K) (Sym.cons i m) = coord i * mono m := by
  funext x
  simp [mono,Sym.val_eq_coe,Sym.coe_cons]

theorem multiply_coord (i : Option ι) {u : ℕ} {f : (ι → K) → K}
    (hf : f ∈ polys ι K u) : coord i * f ∈ polys ι K (u+1) := by
  unfold polys at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m,rfl⟩ := hf
    rw [← mono_cons]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hf

theorem degree_dim [Fintype ι] (u : ℕ) :
    Module.finrank K (polys ι K u) ≤ (Fintype.card ι + u).choose u := by
  classical
  unfold polys
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  refine (Fintype.card_range_le _).trans ?_
  rw [Sym.card_sym_eq_choose,Fintype.card_option]
  exact le_of_eq (congrArg (fun n => Nat.choose n u) (by omega))

variable [Fintype ι]

def affine (A : Option ι → η → K) (x : ι → K) (j : η) : K :=
  ∑ i, A i j * coord i x

theorem pull_mono (A : Option ι → η → K) {u : ℕ} (m : Sym (Option η) u) :
    mono m ∘ affine A ∈ polys ι K u := by
  induction u with
  | zero =>
    have eq : mono m ∘ affine A = mono (K:=K) (Sym.nil : Sym (Option ι) 0) := by
      funext x
      have e : m.val = 0 := Multiset.card_eq_zero.mp m.property
      simp only [Function.comp_apply,mono,e]
      simp [Sym.nil]
    rw [eq]
    exact Submodule.subset_span (Set.mem_range_self _)
  | succ u ih =>
    obtain ⟨j,m,rfl⟩ := m.exists_eq_cons_of_succ
    rw [mono_cons]
    cases j with
    | none => exact multiply_coord none (ih m)
    | some j =>
      have eq : (coord (some j) * mono m) ∘ affine A =
          ∑ i, (A i j) • (coord i * (mono m ∘ affine A)) := by
        funext x
        simp only [Function.comp_apply, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change (∑ i, A i j * coord i x) * _ = _
        rw [sum_mul]
        simp only [mul_assoc]
      rw [eq]
      exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (multiply_coord _ (ih m))

theorem pull (A : Option ι → η → K) {u : ℕ} {f : (η → K) → K}
    (hf : f ∈ polys η K u) : f ∘ affine A ∈ polys ι K u := by
  unfold polys at hf
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨m,rfl⟩ := hf; exact pull_mono A m
  | zero => exact Submodule.zero_mem _
  | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf


/-- A triangular evaluation matrix certifies independence, even when
only a subset of the inputs are assigned a first successful test. -/
theorem occupied [LinearOrder I] [Fintype I] [Fintype K] [DecidableEq ι]
    (u : ℕ) (P : I → (ι → K) → K) (degree : ∀ i, P i ∈ polys ι K u)
    (S : Finset I) (first : ∀ i ∈ S, ∃ x, P i x ≠ 0 ∧ ∀ j < i, P j x = 0) :
    S.card ≤ (Fintype.card ι + u).choose u := by
  classical
  let v : S → polys ι K u := fun i => ⟨P i.val, degree i.val⟩
  have lin : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra h
    let bad := univ.filter fun j => g j ≠ 0
    have nonempty : bad.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    obtain ⟨k,hk,top⟩ := bad.exists_max_image (fun j => j.val) nonempty
    obtain ⟨x,hnz,earlier⟩ := first k.val k.property
    have e := congrArg (fun f : polys ι K u => f.val x) hg
    simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Submodule.coe_zero,Pi.zero_apply] at e
    change ∑ j : S, g j * P j.val x = 0 at e
    rw [sum_eq_single_of_mem k (mem_univ _) ?_] at e
    · exact mul_ne_zero (mem_filter.mp hk).2 hnz e
    · intro j _ ne
      by_cases zero : g j = 0
      · rw [zero,zero_mul]
      · have le := top j (mem_filter.mpr ⟨mem_univ _,zero⟩)
        have lt : j.val < k.val := lt_of_le_of_ne le (fun eq => ne (Subtype.ext eq))
        rw [earlier _ lt, mul_zero]
  rw [← Fintype.card_coe]
  exact lin.fintype_card_le_finrank.trans (degree_dim (K:=K) _)
end Degree
end Affine16

namespace Affine16
open Finset
noncomputable section Average
variable {α β : Type*} [Fintype α] [Fintype β]

def avg (f : α → ℝ) := (∑ i, f i)/(Fintype.card α : ℝ)

theorem avg_const [Nonempty α] (a : ℝ) : avg (fun _ : α => a) = a := by
  unfold avg
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem avg_sum (f : α → β → ℝ) :
    avg (fun a => ∑ b, f a b) = ∑ b, avg (fun a => f a b) := by
  simp only [avg]
  rw [sum_comm, sum_div]

theorem avg_mono {f g : α → ℝ} (l : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => l i) (by positivity)

theorem swap_avg (f : α → β → ℝ) :
    avg (fun a => avg (fun b => f a b)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg, ← sum_div]
  rw [sum_comm, div_right_comm]

theorem translated [AddCommGroup α] (f : α → ℝ) (a : α) :
    avg (fun x => f (x+a)) = avg f := by
  apply congrArg (fun y => y / (Fintype.card α : ℝ))
  exact Equiv.sum_comp (Equiv.addRight a) f

theorem uniform [AddCommGroup α] [AddCommGroup β]
    (T : α → β) (add : ∀ x y, T (x+y) = T x + T y)
    (onto : Function.Surjective T) (f : β → ℝ) : avg (fun a => f (T a)) = avg f := by
  have eq (b : β) : avg (fun a => f (T a + b)) = avg (fun a => f (T a)) := by
    obtain ⟨a,rfl⟩ := onto b
    simp_rw [← add]
    exact translated (fun x => f (T x)) a
  have eq' (a : α) : avg (fun b => f (T a + b)) = avg f := by
    simp_rw [add_comm (T a)]
    exact translated f _
  have h := swap_avg (fun a b => f (T a + b))
  simp_rw [eq,eq',avg_const] at h
  exact h.symm

theorem avg_prod (f : α → ℝ) (g : β → ℝ) :
    avg (fun x : α × β => f x.1 * g x.2) = avg f * avg g := by
  unfold avg
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul]
  rw [div_mul_div_comm]

theorem avg_cauchy (f g : α → ℝ) :
    avg (fun a => f a * g a)^2 ≤ avg (fun a => (f a)^2) * avg (fun a => (g a)^2) := by
  unfold avg
  rw [div_pow,div_mul_div_comm,sq (Fintype.card α : ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)

end Average
end Affine16

namespace Affine16
open Finset
noncomputable section Uniform
variable {ι η K : Type*} [Field K] [Fintype ι]

theorem affine_add (A B : Option ι → η → K) (x : ι → K) :
    affine (A+B) x = affine A x + affine B x := by
  funext j
  simp [affine,add_mul,sum_add_distrib]

theorem affine_onto (x : ι → K) :
    Function.Surjective (fun A : Option ι → η → K => affine A x) := by
  intro a
  refine ⟨fun i => i.elim a (fun _ => 0), ?_⟩
  funext j
  simp [affine,Fintype.sum_option,coord]

theorem affine_two {x y : ι → K} (ne : x ≠ y) :
    Function.Surjective (fun A : Option ι → η → K => (affine A x,affine A y)) := by
  classical
  obtain ⟨i,diff⟩ := Function.ne_iff.mp ne
  intro z
  obtain ⟨a,b⟩ := z
  let c := fun j => (a j - b j)/(x i - y i)
  let A : Option ι → η → K := fun k =>
    k.elim (fun j => a j - c j * x i) (fun k => if k=i then c else 0)
  have at_point (t : ι → K) (j : η) : affine A t j = a j - c j * x i + c j * t i := by
    simp [affine,A,Fintype.sum_option,coord,ite_apply]
  refine ⟨A,Prod.ext ?_ ?_⟩
  · funext j
    exact (at_point x j).trans (sub_add_cancel _ _)
  · funext j
    apply (at_point y j).trans
    have h : c j * (x i - y i) = a j - b j := div_mul_cancel₀ _ (sub_ne_zero.mpr diff)
    calc _ = a j - c j * (x i - y i) := by ring
         _ = b j := by rw [h]; ring

variable [Fintype K] [Fintype η] [DecidableEq ι] [DecidableEq η]

theorem single_avg (x : ι → K) (f : (η → K) → ℝ) :
    avg (fun A => f (affine A x)) = avg f :=
  uniform (fun A => affine A x) (fun A B => affine_add A B _) (affine_onto _) f

theorem pair_avg {x y : ι → K} (ne : x ≠ y) (f g : (η → K) → ℝ) :
    avg (fun A => f (affine A x) * g (affine A y)) = avg f * avg g := by
  rw [← avg_prod]
  exact uniform (fun A => (affine A x,affine A y))
    (fun A B => Prod.ext (affine_add A B _) (affine_add A B _))
    (affine_two ne) (fun z => f z.1 * g z.2)

end Uniform
end Affine16

namespace Affine16
open Finset
noncomputable section Moment
variable {α β : Type*} [Fintype α] [Fintype β]

def alive (z : ℝ) : ℝ := if z = 0 then 0 else 1

theorem alive_sq (z : ℝ) : (alive z)^2 = alive z := by
  unfold alive; split <;> simp

theorem alive_mult (z : ℝ) : z * alive z = z := by
  by_cases h : z = 0 <;> simp [h,alive]

theorem avg_alive (f : α → ℝ) (p a : ℝ)
    (mean : avg f = p) (moment : avg (fun x => f x ^ 2) ≤ p*a)
    (hp : 0 ≤ p) (ha : 0 < a) : p/a ≤ avg (fun x => alive (f x)) := by
  have nn : 0 ≤ avg (fun x => alive (f x)) := by
    unfold avg
    refine div_nonneg (sum_nonneg fun i _ => ?_) (by positivity)
    unfold alive; split <;> simp
  rcases hp.eq_or_lt with h|h
  · rw [← h, zero_div]; exact nn
  have cs := avg_cauchy f (fun x => alive (f x))
  simp only [alive_mult,alive_sq,mean] at cs
  rw [div_le_iff₀ ha]
  apply le_of_mul_le_mul_left _ h
  calc
    _ = p^2 := by ring
    _ ≤ _ := cs
    _ ≤ _ := (mul_le_mul_of_nonneg_right moment nn).trans (by ring_nf; exact le_rfl)

theorem second (T : α → β → ℝ) (p : ℝ)
    (diagonal : ∀ j, avg (fun x => T x j * T x j) = p)
    (pair : ∀ j k, j ≠ k → avg (fun x => T x j * T x k) = p*p) :
    avg (fun x => (∑ j, T x j)^2) =
      Fintype.card β * p * (1 + ((Fintype.card β : ℝ)-1)*p) := by
  classical
  have expand (j k : β) :
      avg (fun x => T x j * T x k) = p*p + if k=j then p-p*p else 0 := by
    by_cases eq : k=j
    · rw [if_pos eq,eq,diagonal]; ring
    · rw [if_neg eq,pair _ _ (Ne.symm eq),add_zero]
  have eq (x : α) : (∑ j, T x j)^2 = ∑ j, ∑ k, T x j * T x k := by
    rw [sq, sum_mul]
    simp only [mul_sum]
  simp_rw [eq,avg_sum,expand]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
  ring

end Moment
end Affine16

namespace Affine16
open Finset
noncomputable section Restrict
variable {ι η I K : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype η]
  [DecidableEq ι] [DecidableEq η]

def ind (S : Finset (η → K)) (y : η → K) : ℝ := by classical exact if y ∈ S then 1 else 0

def count (S : Finset (η → K)) (A : Option ι → η → K) : ℝ :=
  ∑ x, ind S (affine A x)

omit [Field K] [Fintype K] [DecidableEq η] in
theorem ind_mul (S : Finset (η → K)) (y : η → K) : ind S y * ind S y = ind S y := by
  unfold ind; split <;> simp

omit [DecidableEq η] in
theorem count_pos (S : Finset (η → K)) (A : Option ι → η → K) (nz : count S A ≠ 0) :
    ∃ x, affine A x ∈ S := by
  by_contra! miss
  simp [count,ind,miss] at nz

theorem hit_bound (S : Finset (η → K)) :
    let p := avg (ind S)
    let N := (Fintype.card (ι → K) : ℝ)
    N*p/(1+(N-1)*p) ≤ avg (fun A : Option ι → η → K => alive (count S A)) := by
  intro p N
  let T := fun (A : Option ι → η → K) (x : ι → K) => ind S (affine A x)
  have mean : avg (count (ι:=ι) S) = N*p := by
    unfold count
    rw [avg_sum]
    simp only [single_avg,sum_const,card_univ,nsmul_eq_mul]
    rfl
  have diag (x : ι → K) : avg (fun A => T A x * T A x) = p := by
    simp only [T,ind_mul]
    exact single_avg _ _
  have moment := second T p diag (fun _ _ ne => pair_avg ne (ind S) (ind S))
  have nn : 0 ≤ p := by
    unfold p avg
    refine div_nonneg (sum_nonneg fun i _ => ?_) (by positivity)
    unfold ind; split <;> simp
  have one : 1 ≤ N := by
    unfold N
    exact_mod_cast (show 1 ≤ Fintype.card (ι → K) from Fintype.card_pos)
  exact avg_alive _ _ _ mean moment.le (mul_nonneg (by linarith) nn)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith) nn))

variable [Fintype I] [LinearOrder I]

omit [DecidableEq η] in
theorem first_bound (u : ℕ) (P : I → (η → K) → K) (degree : ∀ i, P i ∈ polys η K u)
    (S : I → Finset (η → K))
    (first : ∀ i, ∀ y ∈ S i, P i y ≠ 0 ∧ ∀ j < i, P j y = 0)
    (A : Option ι → η → K) :
    (∑ i, alive (count (S i) A)) ≤ (((Fintype.card ι + u).choose u) : ℝ) := by
  let V := univ.filter fun i => count (S i) A ≠ 0
  have eq : (∑ i, alive (count (S i) A)) = (V.card:ℝ) := by
    calc
      _ = ∑ i ∈ V, (1:ℝ) := by
        unfold V
        rw [sum_filter]
        refine sum_congr rfl ?_
        intro i _
        by_cases h : count (S i) A = 0 <;> simp [alive,h]
      _ = _ := by simp
  rw [eq]
  apply Nat.cast_le.mpr
  apply occupied u (fun i => P i ∘ affine A) (fun i => pull _ (degree i))
  intro i hi
  obtain ⟨x,hx⟩ := count_pos _ _ (mem_filter.mp hi).2
  exact ⟨x,first i _ hx⟩

/-- Uniform inputs, arbitrary finite field, arbitrary ordered tests.
One may leave some seeds unlabelled. The label sets S_i need only be
subsets of those on which i is the first successful test. -/
theorem first_hit (d u : ℕ) (P : I → (η → K) → K)
    (degree : ∀ i, P i ∈ polys η K u)
    (S : I → Finset (η → K))
    (first : ∀ i, ∀ y ∈ S i, P i y ≠ 0 ∧ ∀ j < i, P j y = 0) :
    let N := (Fintype.card K : ℝ)^d
    let p := fun i => avg (ind (S i))
    (∑ i, N*p i/(1+(N-1)*p i)) ≤ (((d+u).choose u):ℝ) := by
  intro N p
  let maps := Option (Fin d) → η → K
  have eq : (Fintype.card (Fin d → K) : ℝ) = N := by
    simp [N]
  calc
    _ ≤ ∑ i, avg (fun A : maps => alive (count (S i) A)) := by
      refine sum_le_sum ?_
      intro i _
      rw [← eq]
      exact hit_bound (ι:=Fin d) (S i)
    _ = avg (fun A : maps => ∑ i, alive (count (S i) A)) := (avg_sum _).symm
    _ ≤ avg (fun _ : maps => (((d+u).choose u):ℝ)) := by
      apply avg_mono
      intro A
      simpa only [Fintype.card_fin] using first_bound u P degree S first A
    _ = _ := avg_const _

end Restrict
end Affine16

namespace Affine16
open Finset
noncomputable section Compress
variable {α : Type*} [Fintype α] [Nonempty α]

theorem mean_miss (c : α → ℝ) (p N : ℝ) (hp : 0 ≤ p) (hN : 1 ≤ N)
    (bound : N*p/(1+(N-1)*p) ≤ avg (fun a => alive (c a))) :
    avg (fun a => p * (1-alive (c a))) ≤ p/(1+(N-1)*p) := by
  have den : 0 < 1+(N-1)*p :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith) hp)
  have eq : avg (fun a => p * (1-alive (c a))) = p*(1-avg (fun a => alive (c a))) := by
    unfold avg
    rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  rw [eq]
  calc
    _ ≤ p*(1-N*p/(1+(N-1)*p)) := by gcongr
    _ ≤ _ := by
      rw [le_div_iff₀ den, mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ den.ne']
      nlinarith [sq_nonneg p]

theorem below_mean (f : α → ℝ) (B : ℝ) (bound : avg f ≤ B) : ∃ a, f a ≤ B := by
  by_contra! bad
  have gt : avg (fun _ : α => B) < avg f := by
    apply div_lt_div_of_pos_right _ (by positivity : 0 < (Fintype.card α : ℝ))
    exact sum_lt_sum_of_nonempty univ_nonempty (fun x _ => bad x)
  rw [avg_const] at gt
  exact bound.not_gt gt

variable {η I K : Type*} [Field K] [Fintype K] [Fintype η] [DecidableEq η]
  [Fintype I] [LinearOrder I]

/-- At most H first-hit rules suffice to lose at most H/N mass.
The retained rules can all be taken from the image of one affine map. -/
theorem compress (d u : ℕ) (P : I → (η → K) → K)
    (degree : ∀ i, P i ∈ polys η K u)
    (S : I → Finset (η → K))
    (first : ∀ i, ∀ y ∈ S i, P i y ≠ 0 ∧ ∀ j < i, P j y = 0) :
    let N := (Fintype.card K : ℝ)^d
    let H := (d+u).choose u
    let p := fun i => avg (ind (S i))
    ∃ (A : Option (Fin d) → η → K) (V : Finset I), V.card ≤ H ∧
      (∀ i, i ∈ V ↔ ∃ x, affine A x ∈ S i) ∧
      (∑ i with i ∉ V, p i) ≤ H / N := by
  intro N H p
  let maps := Option (Fin d) → η → K
  let f := fun A : maps => ∑ i, p i * (1-alive (count (S i) A))
  have eq : (Fintype.card (Fin d → K) : ℝ) = N := by simp [N]
  have one : 1 ≤ N := by
    rw [← eq]
    exact_mod_cast (show 1 ≤ Fintype.card (Fin d → K) from Fintype.card_pos)
  have pos : 0 < N := by linarith
  have mean : avg f ≤ H / N := by
    unfold f
    rw [avg_sum, le_div_iff₀ pos, sum_mul]
    refine le_trans ?_ (first_hit d u P degree S first)
    refine sum_le_sum ?_
    intro i _
    have hi : 0 ≤ p i := by
      unfold p avg
      refine div_nonneg (sum_nonneg fun _ _ => ?_) (by positivity)
      unfold ind; split <;> simp
    have occ := hit_bound (ι:=Fin d) (S i)
    dsimp only at occ
    rw [eq] at occ
    have h := mean_miss _ _ _ hi one occ
    change _ ≤ (N * p i) / (1+(N-1)*p i)
    rw [mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  obtain ⟨A,hA⟩ := below_mean f _ mean
  let V := univ.filter fun i => count (S i) A ≠ 0
  refine ⟨A,V,?_,?_,?_⟩
  · have bound := first_bound u P degree S first A
    rw [Fintype.card_fin] at bound
    have eq' : (V.card : ℝ) = ∑ i, alive (count (S i) A) := by
      calc
        _ = ∑ i ∈ V, (1:ℝ) := by simp
        _ = _ := by
          unfold V
          rw [sum_filter]
          refine sum_congr rfl ?_
          intro i _
          by_cases h : count (S i) A = 0 <;> simp [alive,h]
    exact Nat.cast_le.mp (eq'.le.trans bound)
  · intro i
    simp only [V, mem_filter, mem_univ,true_and]
    refine ⟨count_pos _ _, ?_⟩
    rintro ⟨x,hx⟩
    apply ne_of_gt
    unfold count
    refine sum_pos' ?_ ⟨x,mem_univ _,?_⟩
    · intro y _
      unfold ind; split <;> simp
    · simp [ind,hx]
  · refine le_trans (le_of_eq ?_) hA
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro i _
    by_cases h : count (S i) A = 0 <;> simp [V,alive,h]
end Compress
end Affine16
