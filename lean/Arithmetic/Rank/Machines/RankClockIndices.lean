import Arithmetic.Rank.Machines.RankClockSizes
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin

/-!
Finite level labels. The pointwise size inequalities give injections
from the active source labels to target labels at the same level.
-/
namespace RankClock
open Finset
noncomputable section
variable {I J : Type*}

def count [Fintype I] (p : I → Option ℕ) (j : ℕ) :=
  Fintype.card {i // p i = some j}

theorem count_sum [Fintype I] (p : I → Option ℕ) (j : ℕ) :
    count p j = ∑ i : I, if p i = some j then 1 else 0 := by
  rw [count,Fintype.card_subtype,sum_boole,Nat.cast_id]

theorem labels (k n : ℕ) (w : ℕ → ℕ)
    (h : ∑ j ∈ range k, w j ≤ n)
    (hzero : ∀ j, k ≤ j → w j = 0) :
    ∃ p : Fin n → Option ℕ, ∀ j, count p j = w j := by
  let T := Σ j : Fin k, Fin (w j)
  let A := T ⊕ Fin (n - Fintype.card T)
  have hc : Fintype.card T = ∑ j ∈ range k, w j := by
    unfold T
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range w k
  have hs : Fintype.card (Fin n) = Fintype.card A := by
    unfold A
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le (hc.le.trans h)]
  let e := Fintype.equivOfCardEq hs
  let q : A → Option ℕ := Sum.elim (fun a => some a.1.val) (fun _ => none)
  refine ⟨q ∘ e,fun j => ?_⟩
  rw [count_sum]
  change (∑ i : Fin n, if q (e i) = some j then 1 else 0) = w j
  rw [Equiv.sum_comp e (fun i => if q i = some j then 1 else 0)]
  unfold A q T
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [Sum.elim_inl, Sum.elim_inr, Option.some.injEq, reduceCtorEq, if_false,
    sum_const_zero, add_zero, sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_ite,
    mul_one,mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = j then w i else 0) k]
  simp only [sum_ite_eq',mem_range]
  split
  · rfl
  · exact (hzero _ (by omega)).symm

def earlier : Option ℕ → Option ℕ
  | some (j+1) => some j
  | _ => none

def emitting : Option ℕ → Option ℕ
  | some j => if emit j = 1 then some j else none
  | none => none

def starting : Option ℕ → Option ℕ
  | some 0 => some 0
  | _ => none

def twice (p : I → Option ℕ) : I ⊕ I → Option ℕ := Sum.elim p p

theorem earlier_iff (v : Option ℕ) (j : ℕ) :
    earlier v = some j ↔ v = some (j+1) := by
  cases v with
  | none => simp [earlier]
  | some k => cases k <;> simp [earlier]

theorem emitting_iff (v : Option ℕ) (j : ℕ) :
    emitting v = some j ↔ v = some j ∧ emit j = 1 := by
  cases v with
  | none => simp [emitting]
  | some k =>
    simp only [emitting]
    split <;> simp_all <;> aesop

theorem starting_iff (v : Option ℕ) (j : ℕ) :
    starting v = some j ↔ v = some 0 ∧ j = 0 := by
  cases v with
  | none => simp [starting]
  | some k => cases k <;> simp [starting,eq_comm]

theorem count_sum_type [Fintype I] [Fintype J] (p : I → Option ℕ)
    (q : J → Option ℕ) (j : ℕ) :
    count (Sum.elim p q) j = count p j + count q j := by
  simp only [count_sum,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem count_twice [Fintype I] (p : I → Option ℕ) (j : ℕ) :
    count (twice p) j = 2*count p j := by rw [twice,count_sum_type,two_mul]

theorem count_earlier [Fintype I] (p : I → Option ℕ) (j : ℕ) :
    count (earlier ∘ p) j = count p (j+1) := by
  simp only [count_sum,Function.comp_apply,earlier_iff]

theorem count_emitting [Fintype I] (p : I → Option ℕ) (j : ℕ) :
    count (emitting ∘ p) j = emit j * count p j := by
  by_cases h : emit j = 1
  · simp [count_sum,emitting_iff,h]
  · have h₀ : emit j = 0 := by have := emit_le j; omega
    simp [count_sum,emitting_iff,h₀]

def Index (p : I → Option ℕ) := Σ j : ℕ, {i : I // p i = some j}

def source (p : I → Option ℕ) : Index p ↪ I where
  toFun i := i.2.1
  inj' := by
    rintro ⟨j,⟨x,hx⟩⟩ ⟨k,⟨y,hy⟩⟩ (he : x=y)
    subst y
    have hj := Option.some.inj (hx.symm.trans hy)
    subst k
    rfl

theorem source_label {p : I → Option ℕ} (x : Index p) :
    p (source p x) = some x.1 := x.2.2

theorem source_none {p : I → Option ℕ} {i : I} (h : p i = none) :
    ¬∃ x, source p x = i := by
  rintro ⟨x,rfl⟩
  rw [source_label x] at h
  contradiction

structure Match (p : I → Option ℕ) (q : J → Option ℕ) where
  dst : Index p ↪ J
  label : ∀ x, q (dst x) = some x.1

theorem match_exists [Fintype I] [Fintype J] {p : I → Option ℕ} {q : J → Option ℕ}
    (h : ∀ j, count p j ≤ count q j) : Nonempty (Match p q) := by
  let f (j : ℕ) : {i // p i = some j} ↪ {i // q i = some j} :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (h j))
  let e : Index p ↪ Index q := Function.Embedding.sigmaMap (Function.Embedding.refl ℕ) f
  exact ⟨⟨e.trans (source q),fun x => (f x.1 x.2).2⟩⟩

structure Layout (I : Type*) where
  p : I → Option ℕ
  q : I → Option ℕ
  start : Match (twice (starting ∘ p)) (fun _ : I => some 0)
  clock : Match (twice (earlier ∘ p)) p
  read : Match (twice q) (Sum.elim (emitting ∘ p) (earlier ∘ q))

theorem layout_exists (k : ℕ) :
    ∃ L : Layout (Fin (total k)), count L.q 0 = readWidth k 0 := by
  obtain ⟨p,hp⟩ := labels k _ (width k) (sum_width k) (fun _ h => width_vanish h)
  obtain ⟨q,hq⟩ := labels k _ (readWidth k) (sum_read k) (fun _ h => read_vanish h)
  have h₁ : Nonempty (Match (twice (starting ∘ p)) (fun _ : Fin (total k) => some 0)) := by
    apply match_exists
    intro j
    rw [count_twice]
    by_cases hj : j = 0
    · subst j
      have h' : count (starting ∘ p) 0 = count p 0 := by simp [count_sum,starting_iff]
      rw [h',hp]
      simpa [count_sum] using start_size k
    · simp [count_sum,starting_iff,hj]
  have h₂ : Nonempty (Match (twice (earlier ∘ p)) p) := by
    apply match_exists
    intro j
    rw [count_twice,count_earlier,hp,hp]
    exact width_step k j
  have h₃ : Nonempty (Match (twice q) (Sum.elim (emitting ∘ p) (earlier ∘ q))) := by
    apply match_exists
    intro j
    rw [count_twice,count_sum_type,count_emitting,count_earlier,hp,hq,hq]
    exact (read_step k j).le
  exact ⟨⟨p,q,Classical.choice h₁,Classical.choice h₂,Classical.choice h₃⟩,hq 0⟩

end
end RankClock
