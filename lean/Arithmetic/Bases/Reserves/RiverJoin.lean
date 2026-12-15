import Arithmetic.Bases.Reserves.RiverAccept

/-! # Costs and errors after one joint draw -/
noncomputable section
open scoped Classical
namespace Rota.Girth.River
open Finset Tree

variable {ι : Type*} [Fintype ι] {n : ℕ} {D : Forest ι}
    {Flag : ι → Option ι → Prop} {L : ι → Option ι → Set (ι × ι)}

def choose (D : Forest ι) (j : ι) (μ : Law (ι × ι)) (S : Set (ι × ι))
    (hp : 3/4 ≤ (joint D j μ).prob (fits j S)) : Law (Set ι) :=
  draw (joint D j μ) (fits j S) (by linarith) merge

def prices (D : Forest ι) (j : ι) (w : ι → ℝ) (z : ι × ι) :=
  cost (D j (some z.1)) w ^ 2 + cost (D z.2 (some z.1)) w ^ 2

lemma choose_cost (j : ι) (μ : Law (ι × ι)) (S : Set (ι × ι))
    (hp : 3/4 ≤ (joint D j μ).prob (fits j S))
    (w : ι → ℝ) (hw : ∀ q, 0 ≤ w q) :
    9 * cost (choose D j μ S hp) w ^ 2 ≤
      24 * μ.avg (fun z ↦ w z.2 ^ 2) + 64 * μ.avg (prices D j w) ∧
    9 * cost (choose D j μ S hp) w ^ 2 ≤
      32 * (μ.avg (fun z ↦ w z.2)) ^ 2 + 64 * μ.avg (prices D j w) := by
  let ν := joint D j μ
  let ξ := selectLaw ν (fits j S) (by linarith only [hp])
  let a : Attempt ι → ℝ := fun t ↦ w t.1.2
  let b : Attempt ι → ℝ := fun t ↦ expense w t.2.1
  let c : Attempt ι → ℝ := fun t ↦ expense w t.2.2
  have ha : 3 * ξ.avg a ≤ 4 * μ.avg (fun z ↦ w z.2) := by
    have he := retain ν hp a a (fun _ ↦ hw _) (fun _ _ ↦ le_rfl)
    simp only [ν,joint_avg,a,Law.avg_const] at he
    exact he
  have ha₂ : 3 * ξ.avg a ^ 2 ≤ 4 * μ.avg (fun z ↦ w z.2 ^ 2) := by
    have he := retain ν hp (fun t ↦ a t ^ 2) (fun t ↦ a t ^ 2)
      (fun _ ↦ sq_nonneg _) (fun _ _ ↦ le_rfl)
    simp only [ν,joint_avg,a,Law.avg_const] at he
    exact (mul_le_mul_of_nonneg_left (avg_sq_le ξ a) (by norm_num)).trans he
  have hb : 3 * ξ.avg b ≤ 4 * μ.avg (fun z ↦ cost (D j (some z.1)) w) := by
    have he := retain ν hp b b (fun _ ↦ expense_nonneg hw _) (fun _ _ ↦ le_rfl)
    simp only [ν,joint_avg,b,independent_avg,Law.avg_const] at he
    exact he
  have hc : 3 * ξ.avg c ≤ 4 * μ.avg (fun z ↦ cost (D z.2 (some z.1)) w) := by
    have he := retain ν hp c c (fun _ ↦ expense_nonneg hw _) (fun _ _ ↦ le_rfl)
    simp only [ν,joint_avg,c,independent_avg,Law.avg_const] at he
    exact he
  have h₁ := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
    (avg_nonneg ξ (f:=a) (fun _ ↦ hw _))) ha 2
  have h₂ := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
    (avg_nonneg ξ (f:=b) (fun _ ↦ expense_nonneg hw _))) hb 2
  have h₃ := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
    (avg_nonneg ξ (f:=c) (fun _ ↦ expense_nonneg hw _))) hc 2
  have h₄ : cost (choose D j μ S hp) w ≤ ξ.avg a + ξ.avg b + ξ.avg c := by
    simp only [choose,cost,draw,bind_avg,point_avg]
    rw [← Law.avg_add,← Law.avg_add]
    exact ξ.avg_mono fun t ↦ expense_insert _ _ _ hw
  have h₅ := pow_le_pow_left₀ (cost_nonneg _ hw) h₄ 2
  have h₆ := avg_sq_le μ fun z ↦ cost (D j (some z.1)) w
  have h₇ := avg_sq_le μ fun z ↦ cost (D z.2 (some z.1)) w
  have hh : (ξ.avg a + ξ.avg b + ξ.avg c)^2 ≤
      2 * ξ.avg a ^ 2 + 4 * ξ.avg b ^ 2 + 4 * ξ.avg c ^ 2 := by
    nlinarith only [sq_nonneg (ξ.avg a - ξ.avg b - ξ.avg c),sq_nonneg (ξ.avg b - ξ.avg c)]
  unfold prices
  rw [Law.avg_add]
  constructor
  · linarith only [h₅,hh,h₂,h₃,h₆,h₇,ha₂]
  · linarith only [h₅,hh,h₂,h₃,h₆,h₇,h₁]

omit [Fintype ι] in
lemma Lists.valid (F : Lists n Flag L) {j : ι} {k : Option ι} (hk : Flag j k)
    (t : Attempt ι) (ht : fits j (L j k) t)
    (ha : Valid Flag L j (some t.1.1) t.2.1) (hb : Valid Flag L t.1.2 (some t.1.1) t.2.2) :
    Valid Flag L j k (merge t) := by
  refine ⟨Plan.branch hk ht.1 ha.1 hb.1 ht.2.1 ha.2 hb.2 ht.2.2.1 ht.2.2.2,?_⟩
  rintro (he | (he | he))
  · exact F.other j k hk _ _ ht.1 he.symm
  · exact ha.2 he
  · exact ht.2.2.1 he

lemma Lists.error (F : Lists n Flag L) {j : ι} {k : Option ι} (hk : Flag j k)
    (μ : Law (ι × ι)) (hp : 3/4 ≤ (joint D j μ).prob (fits j (L j k))) :
    3 * Tree.error Flag L j k (choose D j μ (L j k) hp) ≤
    4 * μ.avg (fun z ↦ Tree.error Flag L j (some z.1) (D j (some z.1)) +
       Tree.error Flag L z.2 (some z.1) (D z.2 (some z.1))) := by
  let A (t : Attempt ι) := ¬ Valid Flag L j (some t.1.1) t.2.1
  let B (t : Attempt ι) := ¬ Valid Flag L t.1.2 (some t.1.1) t.2.2
  let f (t : Attempt ι) := bit (A t) + bit (B t)
  have hn (t : Attempt ι) : 0 ≤ f t := add_nonneg (bit_nonneg _) (bit_nonneg _)
  have hf (t : Attempt ι) (ht : fits j (L j k) t) :
      bit (¬ Valid Flag L j k (merge t)) ≤ f t := by
    refine (bit_mono ?_).trans (bit_or_le (A t) (B t))
    intro he
    by_cases ha : Valid Flag L j (some t.1.1) t.2.1
    · exact Or.inr fun hb ↦ he (F.valid hk t ht ha hb)
    exact Or.inl ha
  have hu := retain (joint D j μ) hp (fun t ↦ bit (¬ Valid Flag L j k (merge t))) f hn hf
  simp only [joint_avg,f,A,B,Law.avg_add,independent_avg,Law.avg_const] at hu
  simp only [choose,draw,Tree.error,bind_prob,point_prob,Law.avg_add]
  exact hu

end Rota.Girth.River
