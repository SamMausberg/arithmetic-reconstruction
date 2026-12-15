import Arithmetic.Readers.StorageSimultaneous

/-!
Realization of an integral pair packing by a bank of linear forms.
The construction successively chooses a shared form, then provides
the remaining private observations.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V I E : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma CanStore.family (cost : I → ℝ) (P : I → Bank K V → Prop)
    (s : Finset I) (h : ∀ i, CanStore (cost i) (P i)) :
    CanStore (∑ i ∈ s, cost i) (fun S => ∀ i ∈ s, P i S) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert i s ni ih =>
    rw [Finset.sum_insert ni]
    apply ((h i).add ih).rearrange le_rfl
    rintro S ⟨p,q⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | js
    · exact p
    · exact q j js

lemma CanStore.one (f : V →ₗ[K] K) :
    CanStore 1 (fun S : Bank K V => f ∈ S) :=
  ⟨{f}, by simp,fun _ hu => hu (Finset.mem_singleton_self _)⟩

lemma extract_one [DecidableEq E] [Fintype E] {x : E → ℕ} {n : ℕ}
    (h : ∑ e, x e = n+1) :
    ∃ (e : E) (y : E → ℕ), x = PolyRank.plusOne y e ∧ ∑ i, y i = n := by
  have p : ∃ e, x e ≠ 0 := by
    by_contra! a
    simp [a] at h
  obtain ⟨e,he⟩ := p
  let y : E → ℕ := fun i => if i = e then x e - 1 else x i
  have id : x = PolyRank.plusOne y e := by
    ext i
    by_cases hi : i=e
    · subst i
      simp only [y,PolyRank.plusOne,if_true]
      omega
    · simp [y,PolyRank.plusOne,hi]
  rw [id,PolyRank.sum_plusOne,if_pos (Finset.mem_univ _)] at h
  exact ⟨e,y,id,by omega⟩

variable [DecidableEq I]

lemma untrim {A G : I → Submodule K V} {e : I × I} {f : V →ₗ[K] K} {S : Bank K V}
    (v : pairKernel A e ≤ LinearMap.ker f) (hf : f ∈ S) (i : I)
    (h : Detect S (trim G e f i) (A i)) : Detect S (G i) (A i) := by
  intro x hx r
  apply h x _ r
  unfold trim
  split
  next hi => exact ⟨hx,r f hf ((incident_le A hi).trans v)⟩
  · exact hx

variable [Fintype I]

def remaining (A G : I → Submodule K V) := ∑ i, (rd (G i) - rd (A i))

lemma trim_price {A G : I → Submodule K V} {e : I × I} {f : V →ₗ[K] K}
    (ne : e.1 ≠ e.2)
    (p : rd (trim G e f e.1) + 1 = rd (G e.1))
    (q : rd (trim G e f e.2) + 1 = rd (G e.2)) :
    remaining A (trim G e f) + 2 = remaining A G := by
  have s (i : I) : rd (G i) - rd (A i) = rd (trim G e f i) - rd (A i) +
      (if i=e.1 then 1 else 0) + (if i=e.2 then 1 else 0) := by
    by_cases a : i=e.1
    · subst i
      rw [if_pos rfl,if_neg ne]
      linarith
    by_cases b : i=e.2
    · subst i
      rw [if_neg a,if_pos rfl]
      linarith
    simp [a,b,trim,incident]
  unfold remaining
  conv_rhs => arg 2; ext i; rw [s i]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

variable [FiniteDimensional K V]

theorem Layout.realize {A G : I → Submodule K V} {x : I × I → ℕ}
    (l : Layout A G x) (n : ℕ) (h : ∑ e, x e = n) :
    CanStore (remaining A G - n) (fun S => ∀ i, Detect S (G i) (A i)) := by
  induction n generalizing G x with
  | zero =>
    have p := CanStore.family (fun i => rd (G i) - rd (A i))
      (fun i S => Detect S (G i) (A i)) Finset.univ (fun i => CanStore.step (l.active i))
    simpa only [Nat.cast_zero,sub_zero,remaining,Finset.mem_univ,forall_const] using p
  | succ n ih =>
    obtain ⟨e,y,rfl,hy⟩ := extract_one h
    obtain ⟨f,ne,v,p,q,l'⟩ := l.peel
    have c := ih l' hy
    apply ((CanStore.one f).add c).rearrange
    · rw [Nat.cast_add,Nat.cast_one,←trim_price (A:=A) ne p q]
      linarith
    · rintro S ⟨hf,det⟩ i
      exact untrim v hf i (det i)

end ExactStorage
end
