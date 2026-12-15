import Arithmetic.Rank.Machines.RankUniversalSizes

/-!
A finite prefix uses one scalar z avoiding 0 and all roots of unity
of orders up to the prefix length. The scalar need only belong to a
finite extension of the original field.
-/
namespace RankUniversal
open LinearMap Module
open RankClock (diag mask earlier starting)
noncomputable section

variable {ι I K : Type*} [Field K] {p : Machine ι} {k : ℕ}

structure Tag (K : Type*) [Field K] (k : ℕ) where
  z : K
  nz : z ≠ 0
  good : ∀ j, 0 < j → j ≤ k → z^j ≠ 1

namespace Tag
variable (t : Tag K k)

def time : Option ℕ → K
  | none => 1
  | some j => t.z^j

def code : Option ℕ → K
  | none => 0
  | some j => weight t.z j

def reg (p : Machine ι) (i : ι) : Option ℕ → K
  | none => 1
  | some j => t.z^(p.run j i)

def bit (p : Machine ι) (i : ι) : Option ℕ → K
  | none => 1
  | some j => if p.run j i = 0 then 1 else 0

def update (p : Machine ι) (r : Rule ι) (v : Option ℕ) : K :=
  Rule.op t.z t.z⁻¹ (t.time v) (fun i => t.reg p i v) (fun i => bit p i v) r

theorem update_value (p : Machine ι) (j : ℕ) (r : Rule ι) :
    t.update p r (some j) = t.z^(Rule.val j (p.run j) r) := by
  induction r with
  | zero => simp [update,Rule.op,Rule.val]
  | one => simp [update,Rule.op,Rule.val]
  | time => rfl
  | copy i => rfl
  | inc i => simp [update,Rule.op,Rule.val,reg,pow_succ']
  | dec i =>
    cases h : p.run j i with
    | zero => simp [update,Rule.op,Rule.val,bit,reg,h]
    | succ l => simp [update,Rule.op,Rule.val,bit,reg,h,pow_succ',inv_mul_cancel_left₀ t.nz]
  | branch i y n hy hn =>
    unfold update at *
    rw [Rule.op,hy,hn]
    by_cases h : p.run j i = 0 <;> simp [Rule.val,bit,h]

theorem update_step (p : Machine ι) (j : ℕ) (i : ι) :
    t.reg p i (some (j+1)) = t.update p (p.update i) (some j) :=
  (t.update_value p j (p.update i)).symm

theorem nz_weight {j : ℕ} (hj : j ≤ k) : weight t.z j ≠ 0 := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    rw [weight]
    exact mul_ne_zero (ih (by omega)) (sub_ne_zero.mpr (t.good _ (Nat.succ_pos _) hj))

theorem back_time (j : ℕ) : t.z⁻¹ * t.time (some (j+1)) = t.time (some j) := by
  simp [time,pow_succ',inv_mul_cancel_left₀ t.nz]

theorem back_weight (j : ℕ) (hj : j+1 ≤ k) :
    (t.code (some (j+1)))⁻¹ * (t.time (some (j+1)) - 1) = (t.code (some j))⁻¹ := by
  have hn := sub_ne_zero.mpr (t.good _ (Nat.succ_pos j) hj)
  simp only [code,time,weight,mul_inv_rev]
  rw [mul_comm _ (weight t.z j)⁻¹,mul_assoc,inv_mul_cancel₀ hn,mul_one]

theorem forward_weight (j : ℕ) :
    t.code (some j) * (t.z * t.time (some j) - 1) = t.code (some (j+1)) := by
  simp only [code,time,weight,pow_succ']

def scale (z : K) : End K (I → K) := z • 1

@[simp] theorem scale_apply (z : K) (x : I → K) : scale z x = z • x := rfl

theorem op_diag (a : I → Option ℕ) (p : Machine ι) (r : Rule ι) (x : I → K) :
    Rule.op (scale t.z) (scale t.z⁻¹) (diag (t.time ∘ a))
        (fun i => diag (t.reg p i ∘ a)) (fun i => diag (bit p i ∘ a)) r x =
      diag (t.update p r ∘ a) x := by
  induction r generalizing x with
  | zero => simp [update,Rule.op,funext_iff]
  | one => simp [update,Rule.op,funext_iff]
  | time => rfl
  | copy i => rfl
  | inc i => simp [update,Rule.op,funext_iff,End.mul_apply,mul_assoc]
  | dec i =>
    funext l
    simp [update,Rule.op,End.mul_apply]
    ring
  | branch i y n hy hn =>
    funext l
    simp only [Rule.op,add_apply,End.mul_apply,hy,hn]
    simp [update,Rule.op]
    ring

end Tag

namespace Layout
variable (l : Layout p k I) (t : Tag K k)

theorem cancel_code (x : I → K) :
    diag (fun i => (t.code (l.a i))⁻¹) (diag (t.code ∘ l.a) x) = diag (mask l.a) x := by
  funext i
  cases h : l.a i with
  | none => simp [h,Tag.code,mask]
  | some j =>
    have hn := t.nz_weight (l.bounded i j h).le
    simp [h,Tag.code,mask,inv_mul_cancel_left₀ hn]

theorem code_cancel (x : I → K) :
    diag (t.code ∘ l.a) (diag (fun i => (t.code (l.a i))⁻¹) x) = diag (mask l.a) x := by
  funext i
  cases h : l.a i with
  | none => simp [h,Tag.code,mask]
  | some j =>
    have hn := t.nz_weight (l.bounded i j h).le
    simp [h,Tag.code,mask,mul_inv_cancel_left₀ hn]

theorem kill_code (x : I → K) :
    diag (mask (starting ∘ l.a)) (diag (fun i => (t.code (l.a i))⁻¹)
      (diag (t.time ∘ l.a) x - x)) = 0 := by
  funext i
  cases h : l.a i with
  | none => simp [h,mask,starting]
  | some j => cases j <;> simp [h,mask,starting,Tag.time]

theorem detect_code (x : I → K) :
    diag (fun i => (t.time (l.a i)-1)⁻¹) (diag (t.time ∘ l.a) x - x) =
      diag (mask l.a) x - diag (mask (starting ∘ l.a)) x := by
  funext i
  cases h : l.a i with
  | none => simp [h,mask,starting,Tag.time]
  | some j =>
    cases j with
    | zero => simp [h,mask,starting,Tag.time]
    | succ j =>
      have hn := sub_ne_zero.mpr (t.good _ (Nat.succ_pos j) (l.bounded i _ h).le)
      simp only [Pi.sub_apply,RankClock.diag_apply,Function.comp_apply,h,Tag.time]
      rw [← sub_one_mul,inv_mul_cancel_left₀ hn]
      simp [mask,h,starting]

theorem init_code (c : ι) (x : I → K) :
    diag (t.reg p c ∘ l.a) (diag (mask (starting ∘ l.a)) x) =
      diag (mask (starting ∘ l.a)) x := by
  funext i
  cases h : l.a i with
  | none => simp [h,mask,starting]
  | some j => cases j <;> simp [h,mask,starting,Tag.reg,Machine.run]

theorem test_code (c : ι) (x : I → K) :
    diag (Tag.bit p c ∘ l.a) (diag (fun i => (t.code (l.a i))⁻¹)
      (diag (t.reg p c ∘ l.a) x - x)) = 0 := by
  funext i
  cases h : l.a i with
  | none => simp [h,Tag.reg]
  | some j => by_cases hc : p.run j c = 0 <;> simp [h,Tag.reg,Tag.bit,hc]

theorem test_inv (c : ι) (x : I → K) :
    diag (fun i => (t.reg p c (l.a i)-1)⁻¹) (diag (t.reg p c ∘ l.a) x - x) =
      x - diag (Tag.bit p c ∘ l.a) x := by
  funext i
  cases h : l.a i with
  | none => simp [h,Tag.reg,Tag.bit]
  | some j =>
    by_cases hc : p.run j c = 0
    · simp [h,Tag.reg,Tag.bit,hc]
    · have hn := sub_ne_zero.mpr (t.good _ (Nat.pos_of_ne_zero hc)
        ((p.bounded j c).trans (l.bounded i _ h).le))
      simp only [Pi.sub_apply,RankClock.diag_apply,Function.comp_apply,h,Tag.reg]
      rw [← sub_one_mul,inv_mul_cancel_left₀ hn]
      simp [Tag.bit,hc]

end Layout
end
end RankUniversal
