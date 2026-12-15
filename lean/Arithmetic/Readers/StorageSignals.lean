import Arithmetic.Readers.StorageEnergy
import Arithmetic.Readers.StorageGini
import Arithmetic.Readers.StorageRules

/-!
Letter signals. Each visited letter gives a one-hot vector minus the
uniform vector. All readers of a cell use its actual stored letter,
so their pair energies are multiples of simultaneous visit counts.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {A V I K : Type*}

def ind (P : V → Prop) (x : V) : ℝ := if P x then 1 else 0

lemma ind_nonneg (P : V → Prop) (x : V) : 0 ≤ ind P x := by
  unfold ind; split <;> norm_num

lemma ind_le (P : V → Prop) (x : V) : ind P x ≤ 1 := by
  unfold ind; split <;> norm_num

lemma ind_sq (P : V → Prop) (x : V) : ind P x * ind P x = ind P x := by
  unfold ind; split <;> norm_num

def atom (a b : A) : ℝ := if b=a then 1 else 0

def stamped (M : V → A) (P : V → Prop) (a : A) (x : V) := ind P x * atom (M x) a

lemma stamped_nonneg (M : V → A) (P : V → Prop) (a : A) (x : V) : 0 ≤ stamped M P a x := by
  unfold stamped atom
  split <;> simp [ind_nonneg]

variable [Fintype A]

lemma atom_sum (a : A) : mass (atom a) = 1 := by simp [mass,atom]

lemma atom_pow (a : A) : (∑ b, atom a b ^ 2) = 1 := by
  have p (b : A) : atom a b ^ 2 = atom a b := by
    unfold atom; split <;> norm_num
  simp only [p]
  exact atom_sum _

lemma atom_norm [Nontrivial A] (a : A) : bSq (atom a) = width A := by
  rw [bSq_formula,atom_sum,atom_pow,width]
  have q : 0 < qsize A := qsize_pos
  field_simp

lemma stamped_sum (M : V → A) (P : V → Prop) (x : V) :
    (∑ a, stamped M P a x) = ind P x := by
  unfold stamped
  rw [← Finset.mul_sum,show ∑ a, atom (M x) a = 1 from atom_sum _,mul_one]

def signal (M : V → A) (P : V → Prop) (a : A) (x : V) := ind P x * bias (atom (M x)) a

lemma signal_eq (M : V → A) (P : V → Prop) (a : A) (x : V) :
    signal M P a x = stamped M P a x - ind P x * (1 / qsize A) := by
  rw [signal,stamped,bias,atom_sum,mul_sub]

variable [Fintype V]

def visits (P : V → Prop) := mean (ind P)

lemma visits_nonneg (P : V → Prop) : 0 ≤ visits P := mean_nonneg (ind_nonneg _)

lemma visits_mono {P Q : V → Prop} (h : ∀ x, P x → Q x) : visits P ≤ visits Q := by
  apply mean_mono
  intro x
  by_cases p : P x
  · simp [ind,p,h x p]
  · simpa only [ind,if_neg p] using (ind_nonneg Q x)

def countVisits [Fintype I] (P : I → V → Prop) (x : V) := ∑ i, ind (P i) x

lemma mean_visits [Fintype I] (P : I → V → Prop) :
    mean (countVisits P) = ∑ i, visits (P i) := mean_sum (fun i => ind (P i))

omit [Fintype V] in
lemma countVisits_nat [Fintype I] (P : I → V → Prop) (x : V) :
    ∃ n : ℕ, countVisits P x = n := by
  refine ⟨(Finset.univ.filter (fun i => P i x)).card,?_⟩
  unfold countVisits ind
  rw [←Finset.sum_filter]
  simp

variable [Nontrivial A]

lemma signal_energy (M : V → A) (P Q : V → Prop) :
    crossEnergy (signal M P) (signal M Q) = width A * moment (ind P) (ind Q) := by
  rw [crossEnergy_eq,moment,←mean_mul]
  congr 1
  funext x
  rw [←atom_norm (M x),bSq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  unfold signal
  ring

lemma signal_diag (M : V → A) (P : V → Prop) :
    crossEnergy (signal M P) (signal M P) = width A * visits P := by
  rw [signal_energy,moment,show (fun x => ind P x * ind P x) = ind P from
    funext (ind_sq _),visits]

lemma signal_separated (M : V → A) {P Q : V → Prop} (off : ∀ x, P x → ¬ Q x) :
    crossEnergy (signal M P) (signal M Q) = 0 := by
  have h : (fun x => ind P x * ind Q x) = fun _ => (0:ℝ) := by
    funext x
    by_cases p : P x
    · simp [ind,off x p]
    · simp [ind,p]
  rw [signal_energy,moment,h]
  simp [mean]

lemma signal_total [Fintype I] (M : V → A) (P : I → V → Prop) :
    (∑ i, ∑ j, crossEnergy (signal M (P i)) (signal M (P j))) =
      width A * mean (fun x => countVisits P x ^ 2) := by
  simp only [signal_energy,←Finset.mul_sum]
  have h : (∑ i, ∑ j, moment (ind (P i)) (ind (P j))) =
      moment (countVisits P) (countVisits P) := by
    unfold countVisits
    rw [moment_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [moment_comm _ (ind (P i)),moment_sum]
  rw [h]
  simp only [moment,pow_two]

variable [Field K] [AddCommGroup V] [Module K V]

omit [Fintype V] [Nontrivial A] in
lemma signal_fixed {M : V → A} {P : V → Prop} {G : Submodule K V}
    (p : Fixed G P) (m : ∀ x y, x-y ∈ G → P x → M x = M y) (a : A) :
    Fixed G (signal M P a) := by
  intro x y h
  have e := p x y h
  by_cases hx : P x
  · simp only [signal,ind,e,m x y h hx]
  · simp [signal,ind,hx,show ¬P y from e ▸ hx]

end ExactStorage
end
