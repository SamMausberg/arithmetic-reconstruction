import Arithmetic.Bases.RepeatedPoints.RotaFullCounts
import Arithmetic.Bases.RepeatedPoints.RotaFullTemplates
import Arithmetic.Bases.RepeatedPoints.RotaFullOften

/-! Tests indexed by rows and by points use a common law on all labels.
The same description is used for sets of labels outside a cut. -/

noncomputable section
open scoped Classical
open Set Rota.Girth
namespace Rota.Full.Pick

variable {β ι J E Ω : Type*} [Fintype β] [Fintype ι] [Fintype J] [Fintype E]
    [Fintype Ω] {n d L h k m : ℕ}

omit [Fintype J] in
lemma sum_image (S : Set ι) (u : ι → J) (hu : Function.Injective u) (f : J → ℝ) :
    (∑ j ∈ (u '' S).toFinset, f j) = ∑ i ∈ S.toFinset, f (u i) := by
  symm
  apply Finset.sum_bij (fun i _ ↦ u i)
  · exact fun i hi ↦ mem_toFinset.mpr ⟨i,mem_toFinset.mp hi,rfl⟩
  · exact fun _ _ _ _ h ↦ hu h
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_toFinset.mp hj
    exact ⟨i,mem_toFinset.mpr hi,rfl⟩
  · exact fun _ _ ↦ rfl

theorem testAt (P : Params n d L h k m) (μ : J → Law Ω) (T : E → Set ι)
    (u : E → ι → J) (f : E → J → Ω → ℝ) (hu : ∀ e, Function.Injective (u e))
    (hE : Fintype.card E ≤ n^10) (hT : ∀ e, (T e).ncard ≤ n)
    (hf : ∀ e, ∀ i ∈ T e, ∀ x, 0 ≤ f e (u e i) x ∧ f e (u e i) x ≤ 1) :
    Often (Law.indep μ) n 1 (fun g ↦ ∀ e,
      |(∑ i ∈ (T e).toFinset, f e (u e i) (g (u e i))) -
       ∑ i ∈ (T e).toFinset, (μ (u e i)).avg (f e (u e i))| ≤ (n:ℝ)/k^10) := by
  have ht (e) : (u e '' T e).ncard ≤ n :=
    (ncard_image_of_injective _ (hu e)).le.trans (hT e)
  have hf' (e) (j) (hj : j ∈ u e '' T e) (x) :
      0 ≤ f e j x ∧ f e j x ≤ 1 := by
    obtain ⟨i,hi,rfl⟩ := hj
    exact hf e i hi x
  refine (Often.test P μ (fun e ↦ u e '' T e) f hE ht hf').mono fun g hg e ↦ ?_
  have h := hg e
  rw [← sum_image (T e) _ (hu e) (fun j ↦ f e j (g j)),
      ← sum_image (T e) _ (hu e) (fun j ↦ (μ j).avg (f e j))]
  simpa only [← Set.toFinite_toFinset] using h

theorem countAt (P : Params n d L h k m) (μ : J → Law Ω) (T : E → Set ι)
    (u : E → ι → J) (f : E → J → Ω → Prop) (hu : ∀ e, Function.Injective (u e))
    (hE : Fintype.card E ≤ n^10) (hT : ∀ e, (T e).ncard ≤ n) :
    Often (Law.indep μ) n 1 (fun g ↦ ∀ e,
      |({i ∈ T e | f e (u e i) (g (u e i))}.ncard:ℝ) -
        ∑ i ∈ (T e).toFinset, (μ (u e i)).prob (f e (u e i))| ≤ (n:ℝ)/k^10) := by
  have H := testAt P μ T u (fun e j x ↦ bit (f e j x)) hu hE hT
    (fun _ _ _ _ ↦ ⟨bit_nonneg _,bit_le_one _⟩)
  refine H.mono fun g hg e ↦ ?_
  rw [← bit_sum]
  exact hg e

/-- A family indexed by at most n^10 tests, each failing with probability
at most n^(-11), fails with probability at most n^(-1). -/
lemma often_all (μ : Law Ω) (P : E → Ω → Prop) (hn : 0 < n)
    (hE : Fintype.card E ≤ n^10)
    (hp : ∀ e, μ.prob (fun x ↦ ¬ P e x) ≤ 1/(n:ℝ)^11) :
    Often μ n 1 (fun x ↦ ∀ e, P e x) := by
  unfold Often
  simp only [not_forall, Nat.cast_one]
  refine (μ.prob_exists_le_mul (fun e x ↦ ¬ P e x) hp).trans ?_
  calc
    _ ≤ (n:ℝ)^10 * (1/(n:ℝ)^11) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hE) (by positivity)
    _ = _ := by field_simp

def labels (T : ι → Set β) : Set (ι × β) := {x | x.2 ∈ T x.1}

lemma labels_card (T : ι → Set β) : (labels T).ncard = ∑ i, (T i).ncard := by
  have h : ((labels T).ncard:ℝ) = ∑ i, ((T i).ncard:ℝ) := by
    rw [← sum_bit_set, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ sum_bit_set (T i)
  exact_mod_cast h

lemma labels_loss (T : ι → Set β) (G : Set β) :
    (labels fun i ↦ T i \ G).ncard = loss T G :=
  labels_card _

lemma labels_outside (T : ι → Set β) (A : Set ι) (G : Set β) :
    (labels fun i ↦ if i ∈ A then T i \ G else ∅).ncard = outside T A G := by
  rw [labels_card, outside]
  have h : A.toFinset = Finset.univ.filter (fun i ↦ i ∈ A) := by ext; simp
  rw [h, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by split <;> simp

lemma ncard_bound {α : Type*} [Fintype α] (S : Set α) : S.ncard ≤ Fintype.card α := by
  rw [← Nat.card_eq_fintype_card]
  exact ncard_le_card _

lemma card_two {a b : ℕ} (P : Params n d L h k m)
    (ha : Fintype.card ι ≤ n^a) (hb : Fintype.card β ≤ n^b) (hab : a+b ≤ 10) :
    Fintype.card (ι × β) ≤ n^10 :=
  (card_prod_small ha hb).trans (Nat.pow_le_pow_right P.npos hab)

variable {M : Matroid β} {B : ι → Set β}

lemma block_card (X : Config M B n d L h k m) :
    Fintype.card (Block L h) ≤ n^1 := by simpa using X.par.card_block_le

lemma slot_card (X : Config M B n d L h k m) :
    Fintype.card (Slot h) ≤ n^1 := by
  rw [card_slot, pow_one]
  refine le_trans ?_ X.par.kn
  rw [← X.par.blocks]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ X.par.Lpos)

lemma row_card (X : Config M B n d L h k m) : Fintype.card ι ≤ n^1 := by
  rw [X.input.rows,pow_one]

lemma size_upper (X : Config M B n d L h k m) (s : Block L h) : k*X.size s ≤ 2*n :=
  X.par.size_le (X.groups.width s).2

lemma size_lower (X : Config M B n d L h k m) (s : Block L h) : n ≤ 2*k*X.size s :=
  X.par.floor.trans (Nat.mul_le_mul_left _ (X.groups.width s).1)

lemma size_pos (X : Config M B n d L h k m) (s : Block L h) : 0 < X.size s := by
  by_contra! h
  have h' := size_lower X s
  rw [Nat.eq_zero_of_le_zero h, mul_zero] at h'
  exact (Nat.not_le_of_lt X.par.npos) h'

lemma bound_weight (X : Config M B n d L h k m) (Y : Template X)
    {i : ι} {p : β} (hp : p ∈ X.base i) {s : Block L h} (hs : s ∈ X.passive i) :
    0 ≤ Y.w i p s ∧ Y.w i p s ≤ 2*(L:ℝ)^6/k := by
  have hu := X.unmarked hp
  obtain ⟨h₁,h₂⟩ := Y.w_bound i p hu s hs
  refine ⟨le_trans (by positivity) ((Y.v_lower p hu s).trans h₁), h₂.trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Y.v_upper p hu s) (by norm_num)

lemma weight_le_one (P : Params n d L h k m) : 2*(L:ℝ)^6/k ≤ 1 := by
  rw [div_le_iff₀ P.rkp, one_mul]
  linarith only [P.Lr (q:=6) (by decide), show (0:ℝ) ≤ (L:ℝ)^6 by positivity]

namespace Sampling

/-- The abstract concentration lemmas use the classical equality decision on
their index type. Select the same instance when specializing to labels. -/
scoped instance (priority := high) prodDec {a b : Type*} :
    DecidableEq (a × b) := Classical.typeDecidableEq _

end Sampling
end Rota.Full.Pick
