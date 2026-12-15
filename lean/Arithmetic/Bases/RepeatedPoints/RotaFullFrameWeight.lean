import Arithmetic.Bases.RepeatedPoints.RotaFullFrameSwitch

/-!
# Exponential weights for simultaneous palette control

A single exchange either doubles or halves a relevant weight. Summing
the comparison over unmatched points will cancel the common points in
two columns and give an estimate for their combined load.
-/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Balance

variable {γ ι π : Type*} {b : ℕ}

def flag (Q : Set γ) (x : γ) : ℕ := if x ∈ Q then 1 else 0

lemma flag_le (Q : Set γ) (x : γ) : flag Q x ≤ 1 := by
  unfold flag
  split <;> omega

lemma flag_insert [Finite γ] (Q : Set γ) {X : Set γ} {x : γ} (hx : x ∉ X) :
    (Q ∩ insert x X).ncard = (Q ∩ X).ncard + flag Q x := by
  by_cases h : x ∈ Q
  · have e : Q ∩ insert x X = insert x (Q ∩ X) := by ext; simp; grind
    rw [e,ncard_insert_of_notMem (show x ∉ Q ∩ X from fun hh ↦ hx hh.2),flag,if_pos h]
  have e : Q ∩ insert x X = Q ∩ X := by ext; simp; grind
  rw [e,flag,if_neg h,add_zero]

lemma flag_image [Fintype ι] [Fintype γ] (Q : Set γ) {f : ι → γ} (hf : Injective f) :
    (∑ i, flag Q (f i)) = (Q ∩ range f).ncard := by
  have he : Q ∩ range f = f '' {i | f i ∈ Q} := by
    ext x
    constructor
    · rintro ⟨hx,i,rfl⟩
      exact ⟨i,hx,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨hi,mem_range_self _⟩
  rw [he,ncard_image_of_injOn hf.injOn,ncard_eq_toFinset_card',toFinset_setOf]
  simp only [flag,Finset.sum_boole,Nat.cast_id]

lemma flag_sum [Fintype γ] (Q X : Set γ) :
    (∑ x ∈ X.toFinset, flag Q x) = (Q ∩ X).ncard := by
  simp only [flag,Finset.sum_boole,Nat.cast_id,ncard_eq_toFinset_card']
  congr 1
  ext
  simp [and_comm]

lemma sum_map [Fintype γ] {X Y : Set γ} {g : γ → γ} (hg : BijOn g X Y) (f : γ → ℕ) :
    (∑ x ∈ X.toFinset, f (g x)) = ∑ y ∈ Y.toFinset, f y := by
  refine Finset.sum_bij (fun x _ ↦ g x) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · exact fun _ hx ↦ mem_toFinset.mpr (hg.mapsTo (mem_toFinset.mp hx))
  · exact fun _ hx _ hy he ↦ hg.injOn (mem_toFinset.mp hx) (mem_toFinset.mp hy) he
  · intro y hy
    obtain ⟨x,hx,he⟩ := hg.surjOn (mem_toFinset.mp hy)
    exact ⟨x,mem_toFinset.mpr hx,he⟩

lemma pow_switch {a a' x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1)
    (he : a'+x = a+y) :
    2 * 2^a' + 2^a * x ≤ 2 * 2^a + 2 * (2^a * y) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy with rfl | rfl
  · rw [show a' = a by omega]; omega
  · rw [show a' = a+1 by omega,pow_succ]; omega
  · rw [show a = a'+1 by omega,pow_succ]; omega
  · rw [show a' = a by omega]; omega

def power (b m : ℕ) (Q X : Set γ) : ℕ := 2^(b-m + (Q ∩ X).ncard)

lemma power_step [Finite γ] (b m : ℕ) (Q : Set γ) {X : Set γ} {x y : γ}
    (hx : x ∈ X) (hy : y ∉ X) :
    2 * power b m Q (insert y (X \ {x})) + power b m Q X * flag Q x ≤
      2 * power b m Q X + 2 * (power b m Q X * flag Q y) := by
  apply pow_switch (flag_le _ _) (flag_le _ _)
  rw [flag_insert Q (show y ∉ X \ {x} from fun h ↦ hy h.1)]
  have e := flag_insert Q (show x ∉ X \ {x} by simp)
  rw [insert_diff_singleton,insert_eq_of_mem hx] at e
  omega

variable [Fintype π] (b : ℕ) (Q : π → Set γ) (m : π → ℕ)

def cost (X : Set γ) : ℕ := ∑ i, power b (m i) (Q i) X

def point (X : Set γ) (x : γ) : ℕ :=
  ∑ i, power b (m i) (Q i) X * flag (Q i) x

def load (X Y : Set γ) : ℕ :=
  ∑ i, power b (m i) (Q i) X * (Q i ∩ Y).ncard

lemma cost_step [Finite γ] {X : Set γ} {x y : γ} (hx : x ∈ X) (hy : y ∉ X) :
    2 * cost b Q m (insert y (X \ {x})) + point b Q m X x ≤
      2 * cost b Q m X + 2 * point b Q m X y := by
  simp only [cost,point,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ power_step b (m i) (Q i) hx hy

lemma point_sum [Fintype γ] (X Y : Set γ) :
    (∑ x ∈ Y.toFinset, point b Q m X x) = load b Q m X Y := by
  unfold point load
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,flag_sum]

lemma load_split [Finite γ] (X Y Z : Set γ) :
    load b Q m X (Y \ Z) + load b Q m X (Y ∩ Z) = load b Q m X Y := by
  simp only [load,← Finset.sum_add_distrib,← mul_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show Q i ∩ (Y \ Z) = (Q i ∩ Y) \ Z by ext; simp [and_assoc],
    ← inter_assoc,diff_add_inter]

end Rota.Full.Balance
