import Arithmetic.Rank.Machines.RankTapeWidth
import Arithmetic.Rank.Machines.RankTapeLower
import Arithmetic.Rank.Fields.RankPrimeExact

/-!
Time layers on an exact rank model. The maps for each layer can be glued
independently; inactive coordinates have no outgoing transition.
-/
namespace RankUniversal.Tape.Exact
open Module
open LinearMap (sub_apply)
open RankClock (diag mask starting splitPair joinPair mem_fixed)
noncomputable section
open scoped Classical

variable {ι I K : Type*} [Field K] {m k : ℕ} {p : Writer ι}
  (l : Layout p.base k I) (t : Tag K k)

def slice (j : ℕ) (v : Option ℕ) : K := if v = some j then 1 else 0
def active (v : Option ℕ) (x : I → K) : Prop := ∀ i, l.a i ≠ v → x i = 0

def glue (f : ℕ → End K (I → K)) : End K (I → K) :=
  ∑ j ∈ Finset.range k, f j * diag (slice j ∘ l.a)

theorem on_active {v : Option ℕ} {x : I → K} (hx : active l v x)
    (f : Option ℕ → K) : diag (f ∘ l.a) x = f v • x := by
  funext i
  by_cases h : l.a i = v
  · simp [h]
  · simp [hx _ h]

theorem glue_active (f : ℕ → End K (I → K)) {x : I → K} {j : ℕ}
    (hx : active l (some j) x) : glue l f x = f j x := by
  rw [glue,LinearMap.sum_apply]
  by_cases hj : j < k
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · simp [End.mul_apply,on_active l hx,slice]
    · intro i _ h
      simp [End.mul_apply,on_active l hx,slice,Ne.symm h]
  · have hz : x = 0 := by
      funext i
      exact hx i (fun he => hj (l.bounded i j he))
    simp [hz]

theorem glue_none (f : ℕ → End K (I → K)) {x : I → K} (hx : active l none x) :
    glue l f x = 0 := by
  simp [glue,LinearMap.sum_apply,End.mul_apply,on_active l hx,slice]

theorem active_of_slice {x : I → K} {j : ℕ}
    (h : diag (slice j ∘ l.a) x = x) : active l (some j) x := by
  intro i hi
  simpa [slice,hi] using (congrFun h i).symm

theorem active_single (i : I) (a : K) :
    active l (l.a i) (Pi.single i a) := by
  intro i' hi
  exact Pi.single_eq_of_ne (fun h => hi (congrArg l.a h)) _

theorem slice_step (j r : ℕ) : slice (K:=K) (j+1) (some (r+1)) = slice j (some r) := by
  simp [slice]

def model (m : ℕ) [CharP K m] := Calendar.actual l t (p.projects m)

variable [CharP K m]

theorem right_active {x : I → K} {j : ℕ} (hx : active l (some j) x) :
    active l (some (j+1)) (right (model l t m) x) := by
  apply active_of_slice
  have h := l.pull_clock (slice (j+1)) (slice j) (fun r _ => slice_step j r) x
  rw [on_active l hx,show slice j (some j) = (1:K) by simp [slice],one_smul] at h
  exact congrArg Prod.fst h

theorem left_active {x : I → K} {j : ℕ} (hx : active l (some (j+1)) x) :
    active l (some j) (left (model l t m) x) := by
  apply active_of_slice
  have h := l.push_clock (slice (j+1)) (slice j) (fun r _ => slice_step j r) x 0
  rw [on_active l hx,show slice (j+1) (some (j+1)) = (1:K) by simp [slice],
    one_smul,map_zero] at h
  exact h

theorem right_none {x : I → K} (hx : active l none x) :
    right (model l t m) x = 0 := by
  have h := l.pull_clock (fun _ => (1:K)) (fun v => if v = none then 0 else 1)
    (fun r _ => by simp) x
  rw [on_active l hx,if_pos rfl,zero_smul,map_zero,map_zero] at h
  have he : diag ((fun _ => (1:K)) ∘ l.a) = 1 := by
    ext y i
    simp
  rw [he,twice_apply,End.one_apply,End.one_apply,Prod.mk.eta] at h
  exact congrArg Prod.fst h

theorem initial_active (x : I → K) :
    active l (some 0) ((model l t m).P x) := by
  intro i hi
  change diag (mask (starting ∘ l.a)) x i = 0
  have he : starting (l.a i) = none := by
    cases h : l.a i with
    | none => rfl
    | some r =>
      cases r with
      | zero => exact False.elim (hi h)
      | succ r => rfl
  simp [mask,he]

theorem pow_scale (z : K) (j : ℕ) (x : I → K) :
    ((Tag.scale z)^j) x = z^j • x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',End.mul_apply,Tag.scale_apply,ih,smul_smul,pow_succ']

theorem weight_scale (z : K) (j : ℕ) (x : I → K) :
    weight (Tag.scale z) j x = weight z j • x := by
  induction j generalizing x with
  | zero => simp [weight]
  | succ j ih =>
    rw [weight,End.mul_apply,sub_apply,End.one_apply,pow_scale,ih,weight,mul_smul,sub_smul,one_smul]

theorem level_active {x : I → K} {j : ℕ} (hx : active l (some j) x) :
    x ∈ (model l t m).level j := by
  refine ⟨⟨mem_fixed.mpr ?_,Calendar.mem_agree.mpr ?_⟩,Calendar.mem_agree.mpr ?_⟩
  · change diag (mask l.a) x = x
    funext i
    by_cases h : l.a i = some j
    · simp [mask,h]
    · simp [hx i h]
  · change diag (t.time ∘ l.a) x = ((Tag.scale t.z)^j) x
    rw [on_active l hx,pow_scale]; rfl
  · change diag (t.code ∘ l.a) x = weight (Tag.scale t.z) j x
    rw [on_active l hx,weight_scale]; rfl

end
end RankUniversal.Tape.Exact
