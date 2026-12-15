import Arithmetic.Readers.StorageSaturation
import Arithmetic.Readers.StorageRules
import Arithmetic.Readers.StorageMean

/-!
The conditional entropy lower bound for arbitrary certificates.
An empirical distribution on each visited letter gives a product law
on the whole array. Apply the weighted Kraft inequality to that law.
-/
noncomputable section
open Real Module
open scoped Classical
namespace ExactStorage

variable {I C Q : Type*}

/-- Mass one on the visited letter and zero on all other letters. -/
def hit (T : I → C → Option Q) (c : C) (a : Q) (x : I) : ℝ :=
  if T x c = some a then 1 else 0

def seen (T : I → C → Option Q) (c : C) (x : I) : ℝ :=
  if T x c = none then 0 else 1

lemma hit_nonneg (T : I → C → Option Q) (c : C) (a : Q) (x : I) :
    0 ≤ hit T c a x := by unfold hit; split <;> norm_num

lemma seen_nonneg (T : I → C → Option Q) (c : C) (x : I) :
    0 ≤ seen T c x := by unfold seen; split <;> norm_num

lemma seen_le_one (T : I → C → Option Q) (c : C) (x : I) :
    seen T c x ≤ 1 := by unfold seen; split <;> norm_num

variable [Fintype Q]

lemma sum_hit (T : I → C → Option Q) (c : C) (x : I) :
    (∑ a, hit T c a x) = seen T c x := by
  cases h : T x c with
  | none =>
    have p (a : Q) : (none : Option Q) ≠ some a := fun e => nomatch e
    simp [hit,seen,h,p]
  | some a => simp [hit,seen,h,Option.some_ne_none]

lemma hit_le (T : I → C → Option Q) (c : C) (x : I) :
    (∑ a, hit T c a x) ≤ 1 := by rw [sum_hit]; exact seen_le_one _ _ _

variable [Fintype I]

def freq (T : I → C → Option Q) (c : C) (a : Q) := ∑ i, hit T c a i

def predictor (T : I → C → Option Q) (c : C) (a : Q) :=
  if mass (freq T c) = 0 then (Fintype.card Q : ℝ)⁻¹
  else freq T c a / mass (freq T c)

omit [Fintype Q] in
lemma freq_nonneg (T : I → C → Option Q) (c : C) (a : Q) : 0 ≤ freq T c a :=
  Finset.sum_nonneg fun _ _ => hit_nonneg _ _ _ _

omit [Fintype Q] in
lemma freq_pos {T : I → C → Option Q} {c : C} {a : Q} {x : I} (h : T x c = some a) :
    0 < freq T c a := by
  apply lt_of_lt_of_le _ (le_mass (hit_nonneg T c a) x)
  simp [hit,h]

lemma predictor_nonneg (T : I → C → Option Q) (c : C) (a : Q) : 0 ≤ predictor T c a := by
  unfold predictor
  split
  · positivity
  · exact div_nonneg (freq_nonneg _ _ _) (mass_nonneg (freq_nonneg _ _))

lemma predictor_total [Nonempty Q] (T : I → C → Option Q) (c : C) :
    mass (predictor T c) = 1 := by
  by_cases h : mass (freq T c) = 0
  · unfold predictor
    simp only [if_pos h]
    simp only [mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  · unfold predictor
    simp only [if_neg h]
    unfold mass
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ h

lemma predictor_pos (T : I → C → Option Q) (c : C) (x : I) :
    0 < projectMass (predictor T c) (T x c) := by
  cases h : T x c with
  | none => exact zero_lt_one
  | some a =>
    have ha := freq_pos h
    have hm := ha.trans_le (le_mass (freq_nonneg T c) a)
    simp only [projectMass,predictor,if_neg hm.ne']
    exact div_pos ha hm

lemma predictor_log (T : I → C → Option Q) (c : C) (a : Q) :
    - (freq T c a * log (predictor T c a)) =
      freq T c a * (log (mass (freq T c)) - log (freq T c a)) := by
  rcases (freq_nonneg T c a).eq_or_lt with h|h
  · simp [←h]
  have hm := h.trans_le (le_mass (freq_nonneg T c) a)
  rw [predictor, if_neg hm.ne', log_div h.ne' hm.ne']
  ring

lemma project_log (T : I → C → Option Q) (c : C) (x : I) :
    log (projectMass (predictor T c) (T x c)) =
      ∑ a, hit T c a x * log (predictor T c a) := by
  cases h : T x c with
  | none =>
    have p (a : Q) : (none : Option Q) ≠ some a := fun e => nomatch e
    simp [hit,h,projectMass,p]
  | some a =>
    rw [Fintype.sum_eq_single a]
    · simp [projectMass,hit,h]
    intro b hb
    simp [hit,h,Ne.symm hb]

lemma freq_entropy (T : I → C → Option Q) (c : C) :
    ent (freq T c) = -∑ x, log (projectMass (predictor T c) (T x c)) := by
  simp only [project_log]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul]
  exact (predictor_log T c a).symm

variable [Fintype C]

lemma total_surprisal (T : I → C → Option Q) :
    (∑ c, ent (freq T c)) = -∑ x, log (cylinder (predictor T) (T x)) := by
  have p (x : I) :
      log (cylinder (predictor T) (T x)) =
        ∑ c, log (projectMass (predictor T c) (T x c)) :=
    log_prod _ _ (fun c _ => (predictor_pos T c x).ne')
  simp only [p, freq_entropy,Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
variable {L : Submodule K V} {T : V → C → Option Q}

/-- Entropy lower bound on a list of inputs. -/
lemma kraft_entropy [Nonempty Q] (h : Separates L T) {e : I → V}
    (he : Function.Injective e) :
    (Fintype.card I : ℝ) * (log (Fintype.card I) - log (Fintype.card L)) ≤
      ∑ c, ent (freq (fun i => T (e i)) c) := by
  let R := fun i => T (e i)
  let p := predictor R
  have bound := kraft h (predictor_total R) (predictor_nonneg R) he
  have pos (i : I) : 0 < cylinder p (T (e i)) :=
    Finset.prod_pos fun c _ => predictor_pos R c i
  have G := ent_gibbs_expand (s := fun _ : I => (1 : ℝ))
    (t := fun i => cylinder p (T (e i))) (fun _ => zero_le_one)
    (fun i => (pos i).le) (fun i _ => pos i) bound
  rw [ent_expand] at G
  simp only [mass, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_mul,mul_one,
    log_one] at G
  rw [total_surprisal]
  change _ ≤ -∑ i, log (cylinder p (T (e i)))
  linarith only [G]

omit [Fintype I] [Fintype C] [Fintype Q] in
lemma log_submodule [Fintype K] (G : Submodule K V) :
    log (Fintype.card G) = (finrank K G : ℝ) * log (Fintype.card K) := by
  rw [Module.card_eq_pow_finrank (K := K), Nat.cast_pow, log_pow]

omit [Fintype I] [Fintype C] in
lemma hcond_freq (T : V → C → Option Q) (G : Submodule K V) (c : C) (x : V) :
    hcond G (hit T c) x = (Fintype.card G : ℝ)⁻¹ *
      ent (freq (fun t : G => T (x+t)) c) := by
  rw [← ent_mul]
  rfl

omit [Fintype I] in
lemma hcond_kraft [Fintype K] [Nonempty Q] (h : Separates L T)
    (G : Submodule K V) (x : V) :
    ((finrank K G : ℝ) - finrank K L) * log (Fintype.card K) ≤
      ∑ c, hcond G (hit T c) x := by
  have he : Function.Injective (fun t : G => x + t) := by
    intro a b h
    exact Subtype.ext (add_left_cancel h)
  have p := kraft_entropy h he
  rw [log_submodule,log_submodule] at p
  simp only [hcond_freq, ←Finset.mul_sum]
  rw [←sub_mul] at p
  exact (le_inv_mul_iff₀ (card_pos G)).mpr p

omit [Fintype I] in
theorem certificate_entropy [Fintype K] [Nonempty Q] (h : Separates L T)
    (G : Submodule K V) :
    ((finrank K G : ℝ) - finrank K L) * log (Fintype.card K) ≤
      ∑ c, mean (hcond G (hit T c)) := by
  have p := mean_mono (hcond_kraft h G)
  rw [mean_const, mean_sum] at p
  exact p

end ExactStorage
end
