import Arithmetic.Readers.StorageWitness

/-!
Summation of the four-reader charges. First sum the three ordered
incidences in one row. Then use the numerical four-row inequality
at every input, and finally sum over all physical addresses.
-/
noncomputable section
open Real Module
open scoped Classical
namespace ExactStorage

variable {K V C : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B D E : Submodule K V} {s : V → C → K} {T U R S : V → C → Option K}

def rd (A : Submodule K V) : ℝ := (finrank K A : ℝ)
def dimV (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : ℝ := (finrank K V : ℝ)

def unitPrice (A B D E : Submodule K V) :=
  (dimV K V - rd A) + (rd (cross A B D E) - rd A) + 2 * (rd (pool A B D E) - rd A)

def rowPrice (A B D E : Submodule K V) :=
  unitPrice A B D E + unitPrice A D B E + unitPrice A E B D

def price (A B D E : Submodule K V) :=
  rowPrice A B D E + rowPrice B A D E + rowPrice D A B E + rowPrice E A B D

variable [Fintype K] [Fintype V]

def rowCharge (A B D E : Submodule K V) (T : V → C → Option K) (c : C) :=
  incidence A B D E T c + incidence A D B E T c + incidence A E B D T c

def payments (H A B D E : Submodule K V)
    (T U R S : V → C → Option K) (c : C) (x : V) :=
  rowCost (edge H A B T U c x) (edge H A D T R c x) (edge H A E T S c x)

theorem Private.row_bound (P : Private A s T) (Q : Private B s U)
    (J : Private D s R) (W : Private E s S) (c : C) :
    rowCharge A B D E T c ≤
      mean (payments (deep A B D E) A B D E T U R S c) * log (Fintype.card K) := by
  have i := P.incidence_bound Q J W c
  have j := P.incidence_bound J Q W c
  have k := P.incidence_bound W Q J c
  rw [← deep23 A B D E] at j
  rw [← deep23 A B E D, ← deep34 A B D E] at k
  unfold rowCharge payments rowCost
  rw [mean_add,mean_add,add_mul,add_mul]
  exact add_le_add (add_le_add i j) k

omit [Fintype K] in
lemma pay_cap (H A B D E : Submodule K V) (T U R S : V → C → Option K) (c : C) (x : V) :
    payments H A B D E T U R S c x + payments H B A D E U T R S c x +
    payments H D A B E R T U S c x + payments H E A B D S T U R c x ≤ 12 := by
  unfold payments
  apply four_cost
  all_goals first | exact edge_nonneg _ _ _ _ _ _ _ | exact edge_complement _ _ _ _ _ _ _

omit [Fintype K] in
lemma pay_mean (H A B D E : Submodule K V) (T U R S : V → C → Option K) (c : C) :
    mean (payments H A B D E T U R S c) + mean (payments H B A D E U T R S c) +
    mean (payments H D A B E R T U S c) + mean (payments H E A B D S T U R c) ≤ 12 := by
  have p := mean_mono (pay_cap H A B D E T U R S c)
  simp only [mean_add, mean_const] at p
  exact p

theorem Private.cell_bound (P : Private A s T) (Q : Private B s U)
    (J : Private D s R) (W : Private E s S) (c : C) :
    rowCharge A B D E T c + rowCharge B A D E U c +
      rowCharge D A B E R c + rowCharge E A B D S c ≤ 12 * log (Fintype.card K) := by
  have a := P.row_bound Q J W c
  have b := Q.row_bound P J W c
  have d := J.row_bound P Q W c
  have e := W.row_bound P Q J c
  rw [← deep12 A B D E] at b
  rw [← deep12 A D B E, ← deep23 A B D E] at d
  rw [← deep12 A E B D, ← deep23 A B E D, ← deep34 A B D E] at e
  have p := mul_le_mul_of_nonneg_right (pay_mean (deep A B D E) A B D E T U R S c)
    (alphabet_log_pos K).le
  rw [add_mul, add_mul, add_mul] at p
  exact le_trans (add_le_add (add_le_add (add_le_add a b) d) e) p

variable [Fintype C]

lemma unit_lower (h : Separates A T) (B D E : Submodule K V) :
    unitPrice A B D E * log (Fintype.card K) ≤ ∑ c, incidence A B D E T c := by
  have p := separations_seen h
  have q := certificate_entropy h (cross A B D E)
  have r := certificate_entropy h (pool A B D E)
  simp only [incidence, Finset.sum_add_distrib, ← Finset.mul_sum, unitPrice,rd,dimV]
  linarith only [p,q,r]

lemma row_lower (h : Separates A T) (B D E : Submodule K V) :
    rowPrice A B D E * log (Fintype.card K) ≤ ∑ c, rowCharge A B D E T c := by
  simp only [rowCharge,rowPrice,Finset.sum_add_distrib,add_mul]
  exact add_le_add (add_le_add (unit_lower h B D E) (unit_lower h D B E)) (unit_lower h E B D)

/-- Four-reader converse in dimension form before simplification. -/
theorem Private.price_bound (P : Private A s T) (Q : Private B s U)
    (J : Private D s R) (W : Private E s S) :
    price A B D E ≤ 12 * Fintype.card C := by
  have a := row_lower P.separates B D E
  have b := row_lower Q.separates A D E
  have d := row_lower J.separates A B E
  have e := row_lower W.separates A B D
  have p := Finset.sum_le_sum (s := Finset.univ) (fun c _ => P.cell_bound Q J W c)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at p
  apply le_of_mul_le_mul_right _ (alphabet_log_pos K)
  unfold price
  linarith only [a,b,d,e,p]

end ExactStorage
end
