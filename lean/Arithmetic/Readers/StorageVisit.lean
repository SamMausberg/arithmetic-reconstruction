import Arithmetic.Readers.StorageFlagEnergy

/-!
For a budget-saturating reader, the entropy loss at a cell without
conditioning is zero. This uses only disjointness of answer cylinders,
via the weighted Kraft inequality.
-/
noncomputable section
open Real Module
open scoped Classical
namespace ExactStorage

variable {K V C : Type*}

def storedLetter (s : V → C → K) (c : C) (x : V) := s x c

def used (T : V → C → Option K) (c : C) (x : V) : Prop := T x c ≠ none

variable {T : V → C → Option K} {s : V → C → K}

lemma Realizes.at_visit (p : Realizes s T) {x : V} {c : C} (h : used T c x) :
    T x c = some (storedLetter s c x) := by
  cases a : T x c with
  | none => exact False.elim (h a)
  | some b => rw [storedLetter,p x c b a]

lemma Realizes.hits (p : Realizes s T) (c : C) :
    stamped (storedLetter s c) (used T c) = hit T c := by
  funext a x
  by_cases h : used T c x
  · rw [stamped,ind,if_pos h,one_mul,atom,hit,p.at_visit h]
    simp [eq_comm]
  · have n : T x c = none := by simpa [used] using h
    simp [stamped,ind,h,hit,n]

variable [Field K] [AddCommGroup V] [Module K V]
variable {L : Submodule K V}

lemma Private.visit_fixed (p : Private L s T) (c : C) :
    Fixed L (used T c) := p.fixed.comp (fun t => t c ≠ none)

lemma Private.letter_fixed (p : Private L s T) (c : C) (x y : V) (h : x-y ∈ L)
    (v : used T c x) : storedLetter s c x = storedLetter s c y := by
  have u := p.realizes.at_visit v
  rw [p.fixed x y h] at u
  exact (p.realizes y c _ u).symm

variable [Fintype C] [Fintype K] [Fintype V]

lemma lower_rate {P : C → V → Prop} (h : Separates L T) (G : Submodule K V)
    (eq : ∀ c, hcond G (stamped (storedLetter s c) (P c)) = hcond G (hit T c)) :
    rd G - rd L ≤ ∑ c, symbolRate G (storedLetter s c) (P c) := by
  have b := certificate_entropy h G
  simp only [symbolRate,eq,div_eq_mul_inv,←Finset.sum_mul]
  rw [←div_eq_mul_inv]
  exact (le_div_iff₀ qlog_pos).mpr b

omit [Field K] [Module K V] [Fintype K] in
lemma budget_visits {n : ℕ} (b : Budget n T) :
    (∑ c, visits (used T c)) ≤ (n : ℝ) := by
  have p (x : V) : (∑ c, ind (used T c) x) ≤ (n : ℝ) := by
    have h : ((reads (T x)).card : ℝ) ≤ n := by exact_mod_cast b x
    have z : (∑ c, ind (used T c) x) = ((reads (T x)).card : ℝ) := by
      unfold reads
      rw [←Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : T x c = none <;> simp [ind,used,hc]
    exact z.trans_le h
  have q := mean_mono p
  rw [mean_sum,mean_const] at q
  exact q

theorem Reader.uniform (p : Reader L s T) (c : C) :
    loss (⊤ : Submodule K V) (storedLetter s c) (used T c) = 0 := by
  have b := lower_rate (s:=s) (P:=used T) p.separates ⊤ (fun j => by rw [p.realizes.hits])
  rw [rd_top] at b
  have q := budget_visits p.budget
  rw [demand,Nat.cast_sub L.finrank_le] at q
  change (∑ c, visits (used T c)) ≤ dimV K V - rd L at q
  have z : (∑ j, loss (⊤ : Submodule K V) (storedLetter s j) (used T j)) ≤ 0 := by
    simp only [loss,Finset.sum_sub_distrib]
    exact sub_nonpos.mpr (q.trans b)
  exact le_antisymm ((Finset.single_le_sum
    (fun j _ => loss_nonneg (⊤ : Submodule K V) (storedLetter s j) (used T j))
    (Finset.mem_univ c)).trans z) (loss_nonneg _ _ _)

end ExactStorage
end
