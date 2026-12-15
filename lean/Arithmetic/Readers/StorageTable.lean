import Arithmetic.Readers.StorageEntropy

/-!
The entropy estimate for a sub-measure of a product. This includes a
possibly input-dependent event on which two independent tests succeed.
-/
noncomputable section
open Real
namespace ExactStorage

variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J]

def rowMass (p : I × J → ℝ) (i : I) := ∑ j, p (i,j)
def colMass (p : I × J → ℝ) (j : J) := ∑ i, p (i,j)
def rowLaw (f : I × J → A → ℝ) (i : I) (a : A) := ∑ j, f (i,j) a
def colLaw (f : I × J → A → ℝ) (j : J) (a : A) := ∑ i, f (i,j) a
def jointLaw (f : I × J → A → ℝ) (a : A) := ∑ x, f x a

lemma mass_row (p : I × J → ℝ) : mass (rowMass p) = mass p := by
  simp [mass, rowMass, Fintype.sum_prod_type]

lemma mass_col (p : I × J → ℝ) : mass (colMass p) = mass p := by
  simp only [mass, colMass, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma mass_joint (f : I × J → A → ℝ) :
    mass (jointLaw f) = mass (fun x => mass (f x)) := mass_sum f

omit [Fintype I] in
lemma mass_rowLaw (f : I × J → A → ℝ) (i : I) :
    mass (rowLaw f i) = rowMass (fun x => mass (f x)) i :=
  mass_sum (fun j => f (i,j))

omit [Fintype J] in
lemma mass_colLaw (f : I × J → A → ℝ) (j : J) :
    mass (colLaw f j) = colMass (fun x => mass (f x)) j :=
  mass_sum (fun i => f (i,j))

omit [Fintype A] in
lemma rowLaw_joint (f : I × J → A → ℝ) :
    (fun a => ∑ i, rowLaw f i a) = jointLaw f := by
  funext a
  simp [jointLaw,rowLaw,Fintype.sum_prod_type]

omit [Fintype A] in
lemma colLaw_joint (f : I × J → A → ℝ) :
    (fun a => ∑ j, colLaw f j a) = jointLaw f := by
  funext a
  simp only [jointLaw,colLaw,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- Submodularity for the pairs (X,M) and (Y,M). -/
lemma ent_table_submod {f : I × J → A → ℝ} (hf : ∀ x a, 0 ≤ f x a) :
    ent (jointLaw f) + (∑ x, ent (f x)) + ent (fun x => mass (f x)) ≤
      (∑ i, ent (rowLaw f i)) + (∑ j, ent (colLaw f j)) +
      ent (rowMass (fun x => mass (f x))) + ent (colMass (fun x => mass (f x))) := by
  have a := ent_cond_chain f
  have b := ent_cond_chain (rowLaw f)
  have c := ent_cond_chain (colLaw f)
  simp only [mass_rowLaw,rowLaw_joint] at b
  simp only [mass_colLaw,colLaw_joint] at c
  change _ = ent (jointLaw f) + _ at a
  have point (u : A) :
      ent (fun x => f x u) ≤ ent (fun i => rowLaw f i u) + ent (fun j => colLaw f j u) :=
    ent_subadditive (f := fun i j => f (i,j) u) (fun i j => hf (i,j) u)
  have d := Finset.sum_le_sum (s := Finset.univ) fun u _ => point u
  rw [Finset.sum_add_distrib] at d
  linarith only [a,b,c,d]

omit [Fintype I] in
lemma rowMass_le {p : I × J → ℝ} {r : I → ℝ} {s : J → ℝ}
    (hp : ∀ i j, p (i,j) ≤ r i * s j) (i : I) :
    rowMass p i ≤ r i * mass s := by
  simp only [rowMass, mass, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hp i j

omit [Fintype J] in
lemma colMass_le {p : I × J → ℝ} {r : I → ℝ} {s : J → ℝ}
    (hp : ∀ i j, p (i,j) ≤ r i * s j) (j : J) :
    colMass p j ≤ mass r * s j := by
  simp only [colMass, mass, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hp i j

lemma mass_le_prod {p : I × J → ℝ} {r : I → ℝ} {s : J → ℝ}
    (hp : ∀ i j, p (i,j) ≤ r i * s j) :
    mass p ≤ mass r * mass s := by
  rw [← mass_row]
  unfold mass
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => rowMass_le hp i

/-- Write the log of the dominating product using its two marginals. -/
lemma table_log_bound {p : I × J → ℝ} {r : I → ℝ} {s : J → ℝ}
    (hn : ∀ x, 0 ≤ p x) (hp : ∀ i j, p (i,j) ≤ r i * s j) :
    (∑ x, p x * log (p x)) ≤
      (∑ i, rowMass p i * log (r i)) + (∑ j, colMass p j * log (s j)) := by
  have step (i : I) (j : J) :
      p (i,j) * log (p (i,j)) ≤ p (i,j) * log (r i) + p (i,j) * log (s j) := by
    rcases (hn (i,j)).eq_or_lt with h|h
    · simp [←h]
    have hprod := (h.trans_le (hp i j)).ne'
    rw [← mul_add, ← log_mul (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod)]
    exact mul_le_mul_of_nonneg_left (log_le_log h (hp i j)) h.le
  have t := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => step i j
  simp only [Finset.sum_add_distrib] at t
  simp only [Fintype.sum_prod_type, rowMass, colMass, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i => p (i,j)*log (s j))]
  exact t

/-- A sub-measure of a product has mutual information, times its mass,
at most the discarded mass. -/
lemma ent_table_gap {p : I × J → ℝ} {r : I → ℝ} {s : J → ℝ}
    (hn : ∀ x, 0 ≤ p x) (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j)
    (hp : ∀ i j, p (i,j) ≤ r i * s j) :
    ent (rowMass p) + ent (colMass p) ≤ ent p + (mass r * mass s - mass p) := by
  have posL (i : I) (hi : 0 < rowMass p i) : 0 < r i := by
    rcases (hr i).eq_or_lt with h|h
    · have t := rowMass_le hp i
      rw [← h, zero_mul] at t
      exact False.elim (hi.not_ge t)
    · exact h
  have posR (j : J) (hj : 0 < colMass p j) : 0 < s j := by
    rcases (hs j).eq_or_lt with h|h
    · have t := colMass_le hp j
      rw [← h, mul_zero] at t
      exact False.elim (hj.not_ge t)
    · exact h
  have a := ent_gibbs_expand (s := rowMass p)
    (fun i => Finset.sum_nonneg fun j _ => hn (i,j)) hr posL le_rfl
  have b := ent_gibbs_expand (s := colMass p)
    (fun j => Finset.sum_nonneg fun i _ => hn (i,j)) hs posR le_rfl
  rw [mass_row] at a
  rw [mass_col] at b
  have c := table_log_bound hn hp
  have h := mass_le_prod hp
  have hlog : mass p * (log (mass r) + log (mass s) - log (mass p)) ≤
      mass r * mass s - mass p := by
    rcases (mass_nonneg hn).eq_or_lt with m|m
    · simpa [←m] using h
    have H := (m.trans_le h).ne'
    rw [← log_mul (left_ne_zero_of_mul H) (right_ne_zero_of_mul H)]
    exact log_step m.le (m.le.trans h) (fun _ => m.trans_le h)
  rw [ent_expand p]
  linarith only [a,b,c,hlog]

end ExactStorage
end
