import Arithmetic.Readers.StoragePairExact
import Arithmetic.Readers.StorageFourLP

/-!
The actual minima. Arbitrary deterministic saturated adaptive schemes
are compared with fixed-address linear banks. Every size predicate is
inhabited before the minimum is used.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V C D I : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma Adaptive.reindex {L : Submodule K V} {s : V → C → K}
    {u : V → Fin (demand L) → Option C} (p : Adaptive L s u) (e : C ≃ D) :
    Adaptive L (fun x j => s x (e.symm j)) (fun x i => (u x i).map e) := by
  have h (x : V) (i : Fin (demand L)) :
      reply (fun y j => s y (e.symm j)) (fun y k => (u y k).map e) x i =
        reply s u x i := by
    dsimp only [reply]
    cases u x i <;> simp
  constructor
  · intro x y i r
    simp only [h] at r
    rw [p.causal x y i r]
  · intro x y r
    simp only [h] at r
    exact p.correct x y r

def adaptiveSize (A : I → Submodule K V) (N b : ℕ) : Prop :=
  ∃ s : (Fin N → V) → Fin b → K, ∀ i, ∃ u, Adaptive (block N (A i)) s u

def linearSize (A : I → Submodule K V) (N b : ℕ) : Prop :=
  ∃ S : Bank K (Fin N → V), S.card = b ∧ ∀ i, HasFixed S (block N (A i))

def adaptiveOpt (A : I → Submodule K V) (N : ℕ) := sInf {b | adaptiveSize A N b}

def linearOpt (A : I → Submodule K V) (N : ℕ) := sInf {b | linearSize A N b}

variable {A : I → Submodule K V} {N b : ℕ}

lemma linearSize.adaptive (p : linearSize A N b) : adaptiveSize A N b := by
  obtain ⟨S,rfl,h⟩ := p
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  refine ⟨fun x j => toStore S x (e.symm j),?_⟩
  intro i
  obtain ⟨u,p⟩ := h i
  exact ⟨_,p.reindex e⟩

lemma adaptiveOpt_le (p : adaptiveSize A N b) : adaptiveOpt A N ≤ b :=
  Nat.sInf_le (show b ∈ {m | adaptiveSize A N m} from p)

lemma linearOpt_le (p : linearSize A N b) : linearOpt A N ≤ b :=
  Nat.sInf_le (show b ∈ {m | linearSize A N m} from p)

section Finite
variable [Fintype I] [FiniteDimensional K V]

lemma minima_exist (A : I → Submodule K V) (N : ℕ) :
    linearSize A N (linearOpt A N) ∧ adaptiveSize A N (adaptiveOpt A N) := by
  obtain ⟨S,_,h⟩ := pair_fixed A N
  have p : linearSize A N S.card := ⟨S,rfl,h⟩
  exact ⟨Nat.sInf_mem (s:={m | linearSize A N m}) ⟨_,p⟩,
    Nat.sInf_mem (s:={m | adaptiveSize A N m}) ⟨_,p.adaptive⟩⟩

lemma opt_compare (A : I → Submodule K V) (N : ℕ) :
    adaptiveOpt A N ≤ linearOpt A N :=
  adaptiveOpt_le (minima_exist A N).1.adaptive

end Finite

variable [Fintype K] [Fintype V]

theorem four_minima (A : Fin 4 → Submodule K V) (N : ℕ) :
    adaptiveOpt A N = ⌈(N:ℝ) * fourRate (A 0) (A 1) (A 2) (A 3)⌉₊ ∧
      linearOpt A N = adaptiveOpt A N := by
  obtain ⟨S,size,a,b,d,e⟩ := four_block_exact N (A 0) (A 1) (A 2) (A 3)
  have p : linearSize A N S.card := by
    refine ⟨S,rfl,?_⟩
    intro i
    fin_cases i
    · exact a
    · exact b
    · exact d
    · exact e
  obtain ⟨s,h⟩ := (minima_exist A N).2
  obtain ⟨_,u⟩ := h 0
  obtain ⟨_,v⟩ := h 1
  obtain ⟨_,j⟩ := h 2
  obtain ⟨_,k⟩ := h 3
  have lo := u.four_block_lower v j k
  rw [Fintype.card_fin] at lo
  have hi := (linearOpt_le p).trans_eq size
  exact ⟨le_antisymm ((opt_compare A N).trans hi) lo,le_antisymm
    (hi.trans lo) (opt_compare A N)⟩

variable [Fintype I] [DecidableEq I]

theorem NoTriple.minima (nt : NoTriple A) (N : ℕ) :
    (N : ℝ) * pairRate A ≤ adaptiveOpt A N ∧ adaptiveOpt A N ≤ linearOpt A N ∧
      (linearOpt A N : ℝ) ≤ N * workload A - ((N/2 : ℕ) : ℝ) * doubledSaving A := by
  obtain ⟨s,h⟩ := (minima_exist A N).2
  choose u hu using h
  have lo := nt.reader_block_lower (fun i => (hu i).reader)
  rw [Fintype.card_fin] at lo
  obtain ⟨S,hs,c⟩ := pair_fixed A N
  exact ⟨lo,opt_compare A N,(Nat.cast_le.mpr (linearOpt_le
    (show linearSize A N S.card from ⟨S,rfl,c⟩))).trans hs⟩

theorem NoTriple.even_minima (nt : NoTriple A) (n : ℕ) :
    (adaptiveOpt A (2*n) : ℝ) = 2 * n * pairRate A ∧
      linearOpt A (2*n) = adaptiveOpt A (2*n) := by
  obtain ⟨p,q,r⟩ := nt.minima (2*n)
  rw [Nat.cast_mul,Nat.cast_ofNat] at p
  rw [Nat.mul_div_cancel_left n (by norm_num : 0 < 2), Nat.cast_mul,Nat.cast_ofNat] at r
  have u : (linearOpt A (2*n) : ℝ) ≤ 2 * n * pairRate A := by
    rw [pairRate]
    linarith only [r]
  exact ⟨le_antisymm ((Nat.cast_le.mpr q).trans u) p,le_antisymm
    (Nat.cast_le.mp (u.trans p)) q⟩

end ExactStorage
end
