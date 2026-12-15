import Arithmetic.Readers.StorageVisit

/-!
Availability from a set of neighbors. On a coset of the joint
incident information, any available letter is forced whenever the
current reader actually visits. Removing such visits does not change
the relevant conditional entropy.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V C I : Type*} [Field K] [AddCommGroup V] [Module K V]

def blocked (A : I → Submodule K V) (T : I → V → C → Option K)
    (j : Finset (I × I)) (c : C) (i : I) (x : V) :=
  ∃ k, i ≠ k ∧ (i,k) ∈ j ∧ ∃ a, claims (A i ⊔ A k) (T k) c x a

def keep (A : I → Submodule K V) (T : I → V → C → Option K)
    (j : Finset (I × I)) (c : C) (i : I) (x : V) :=
  used (T i) c x ∧ ¬blocked A T j c i x

variable {A : I → Submodule K V} {s : V → C → K} {T : I → V → C → Option K}
variable {j k : Finset (I × I)} {c : C} {i l : I} {x : V}

lemma blocked_mono (h : j ⊆ k) (b : blocked A T j c i x) :
    blocked A T k c i x := by
  obtain ⟨u,n,p,v⟩ := b
  exact ⟨u,n,h p,v⟩

lemma blocked_by (A : I → Submodule K V) (ne : i ≠ l) (p : (i,l) ∈ j)
    (t : used (T l) c x) : blocked A T j c i x := by
  cases e : T l x c with
  | none => exact False.elim (t e)
  | some a => exact ⟨l,ne,p,a,claims_here _ e⟩

lemma kept_off (p : keep A T j c i x) (ne : i ≠ l) (u : used (T l) c x) :
    (i,l) ∉ j := fun g => p.2 (blocked_by A ne g u)

variable [DecidableEq I]

lemma blocked_fixed (A : I → Submodule K V) (T : I → V → C → Option K)
    (j : Finset (I × I)) (c : C) (i : I) :
    Fixed (sideCut A i j) (blocked A T j c i) := by
  intro x y h
  apply propext
  have eq (k : I) (ne : i ≠ k) (p : (i,k) ∈ j) :
      claims (A i ⊔ A k) (T k) c x = claims (A i ⊔ A k) (T k) c y :=
    claims_fixed _ _ _ _ _ (sideCut_pair A p ne h)
  constructor
  · rintro ⟨k,ne,p,a,g⟩
    rw [eq k ne p] at g
    exact ⟨k,ne,p,a,g⟩
  · rintro ⟨k,ne,p,a,g⟩
    rw [←eq k ne p] at g
    exact ⟨k,ne,p,a,g⟩

lemma keep_fixed (p : Private (A i) s (T i)) (j : Finset (I × I)) (c : C) :
    Fixed (A i) (keep A T j c i) := by
  intro x y h
  unfold keep
  rw [p.visit_fixed c x y h,blocked_fixed A T j c i x y (sideCut_inc A i j h)]

lemma keep_sliced (h : j ⊆ k) (A : I → Submodule K V) (T : I → V → C → Option K)
    (c : C) (i : I) :
    Sliced (sideCut A i k) (keep A T j c i) (keep A T k c i) := by
  intro x
  by_cases b : blocked A T k c i x
  · right
    intro y hy q
    exact q.2 ((blocked_fixed A T k c i y x hy).symm ▸ b)
  · left
    intro y hy
    have n : ¬blocked A T k c i y := by rw [blocked_fixed A T k c i y x hy]; exact b
    have m : ¬blocked A T j c i y := fun f => n (blocked_mono h f)
    simp [keep,n,m]

lemma keep_aligned (p : ∀ i, Private (A i) s (T i)) (j : Finset (I × I)) (c : C) :
    Aligned A (storedLetter s c) (keep A T j c) :=
  ⟨fun i => keep_fixed (p i) j c,fun i x y h v => (p i).letter_fixed c x y h v.1⟩

variable [Fintype V] [Fintype K]

lemma keep_hcond (p : ∀ i, Private (A i) s (T i)) (j : Finset (I × I)) (i : I) (c : C) :
    hcond (sideCut A i j) (stamped (storedLetter s c) (keep A T j c i)) =
      hcond (sideCut A i j) (hit (T i) c) := by
  ext x
  by_cases b : blocked A T j c i x
  · have z : ∀ y, y-x ∈ sideCut A i j → ¬keep A T j c i y := by
      intro y hy q
      exact q.2 ((blocked_fixed A T j c i y x hy).symm ▸ b)
    obtain ⟨k,ne,ij,a,claim⟩ := b
    rw [(p i).forced (p k) (sideCut_pair A ij ne) claim,hcond,stamp_zero _ z,ent_zero]
  · have z : ∀ y, y-x ∈ sideCut A i j → keep A T j c i y = used (T i) c y := by
      intro y hy
      simp [keep,blocked_fixed A T j c i y x hy,b]
    rw [hcond,stamp_congr _ z,(p i).realizes.hits]
    rfl

variable [Fintype C] [Fintype I]

def flagCharge (A : I → Submodule K V) (s : V → C → K)
    (T : I → V → C → Option K) (j : Finset (I × I)) (c : C) :=
  ∑ i, symbolRate (sideCut A i j) (storedLetter s c) (keep A T j c i)

lemma flag_kraft (p : ∀ i, Private (A i) s (T i)) (j : Finset (I × I)) :
    flagValue A j ≤ ∑ c, flagCharge A s T j c := by
  unfold flagCharge
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun i _ => lower_rate (p i).separates
    (sideCut A i j) (keep_hcond p j i))

end ExactStorage
end
