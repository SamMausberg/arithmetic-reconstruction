import Arithmetic.Bases.Paving.DeltaPaveAnchor
import Arithmetic.Bases.Paving.DeltaPaveFreq

/-! Index the possible obstructions by a family small enough for the counting bound. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

variable {α ι : Type*} {n : ℕ} {R : Rank α} {B : ι → Set α} {A : ι → Fin n → α}
    {F G S : Set α} {a b j l : Fin n}

abbrev Code (n : ℕ) := Fin n × Fin n ⊕ (Fin n × Fin n × Fin n) ⊕
  (Fin n × Fin n × Fin n × Set (Fin n)) ⊕ (Fin n × Fin n × Fin n)

lemma code_card (h : 100 ≤ n) : Fintype.card (Code n) < 2^(26*(n/10)) := by
  have ht : 4*n^3 ≤ 2^n := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ 2 m]
      have h₁ := Nat.mul_le_mul_right (m^2) hm
      have h₂ := Nat.mul_le_mul_right m hm
      nlinarith
  have ha : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hb : n^3 ≤ n^3 * 2^n := Nat.le_mul_of_pos_right _ (by positivity)
  calc
    Fintype.card (Code n) = n^2 + n^3 + n^3 * 2^n + n^3 := by
      simp only [Code,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum,Fintype.card_set]
      ring
    _ ≤ 4 * (n^3 * 2^n) := by omega
    _ = 4*n^3 * 2^n := (mul_assoc _ _ _).symm
    _ ≤ 2^n * 2^n := Nat.mul_le_mul_right _ ht
    _ = 2^(n+n) := (pow_add _ _ _).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

lemma pair_card (a b : Fin n) : ({a,b} : Set (Fin n)).ncard ≤ 2 := by
  simpa using ncard_insert_le a ({b} : Set (Fin n))

lemma Scarce.guard {τ : Type*} [Fintype τ] {Ω : Set τ}
    {p : Prop} {T : τ → Prop} (h : p → Scarce n Ω T) :
    Scarce n Ω (fun A ↦ p ∧ T A) := by
  by_cases hp : p
  · simpa only [hp,true_and] using h hp
  simp [Scarce,hp]

def common (R : Rank α) (A : ι → Fin n → α) (a b : Fin n) :=
  if hyper R A a = hyper R A b then ∅ else hyper R A a ∩ hyper R A b

lemma common_stable (R : Rank α) (a b : Fin n) :
    Stable (ι:=ι) {a,b} (fun A ↦ common R A a b) := by
  intro A A' h
  simp only [common,hyper,h a (by simp),h b (by simp)]

variable [Fintype ι]

def trimmed (R : Rank α) (B : ι → Set α) (A : ι → Fin n → α) (a : Fin n) :=
  if Small B n (hyper R A a) then hyper R A a else ∅

lemma trimmed_stable (R : Rank α) (B : ι → Set α) (a : Fin n) :
    Stable {a} (fun A ↦ trimmed R B A a) := by
  intro A A' h
  simp only [trimmed,hyper,h a (by simp)]

variable [Fintype α]

lemma Input.common_card (X : Input R B n) (hA : Proper B A) (a b : Fin n) :
    (common R A a b).ncard ≤ n := by
  unfold common
  split
  · simp
  rename_i h
  have := X.inter (X.wall hA a) (X.wall hA b) h
  omega

omit [Fintype α] in
lemma trimmed_small (R : Rank α) (B : ι → Set α) (A : ι → Fin n → α)
    (a : Fin n) : Small B n (trimmed R B A a) := by
  unfold trimmed
  split
  · assumption
  simp [Small,weight]

variable [Nonempty α]

lemma label_exists (K : Set α) (n : ℕ) : ∃ f : Fin n → α, K.ncard ≤ n → K ⊆ range f := by
  by_cases h : K.ncard ≤ n ∧ K.Nonempty
  · letI : Nonempty (Fin n) := ⟨⟨0,((ncard_pos (Set.toFinite _)).mpr h.2).trans_le h.1⟩⟩
    have hv : K.encard ≤ (univ : Set (Fin n)).encard := by
      rw [← (Set.toFinite _).cast_ncard_eq,← (Set.toFinite _).cast_ncard_eq,
        ncard_univ,Nat.card_fin]
      exact_mod_cast h.1
    obtain ⟨g,_,hg⟩ := (Set.toFinite K).exists_injOn_of_encard_le hv
    exact ⟨invFunOn g K,fun _ x hx ↦ ⟨g x,hg.leftInvOn_invFunOn hx⟩⟩
  exact ⟨fun _ ↦ Classical.arbitrary α,fun hh x hx ↦ (h ⟨hh,x,hx⟩).elim⟩

def label (K : Set α) (n : ℕ) : Fin n → α :=
  Classical.choose (label_exists K n)

lemma subset_label (h : F.ncard ≤ n) : F ⊆ range (label F n) :=
  Classical.choose_spec (label_exists F n) h

def test (R : Rank α) (B : ι → Set α) : Code n → (ι → Fin n → α) → Prop
  | .inl (a,j), A => j ∉ ({a} : Set (Fin n)) ∧
      2*(n/10) ≤ (column A j ∩ trimmed R B A a).ncard
  | .inr (.inl (a,b,j)), A => j ∉ ({a,b} : Set (Fin n)) ∧
      2*(n/10) ≤ (column A j ∩ common R A a b).ncard
  | .inr (.inr (.inl (a,b,j,M))), A => j ∉ ({a,b} : Set (Fin n)) ∧
      Near R B A j (label (common R A a b) n '' M)
  | .inr (.inr (.inr (a,b,l))), A =>
      3*(n/10) ≤ (eligible R B A {a,b} (label (common R A a b) n l)).ncard

lemma Seed.scarce (D : Seed R B n) (X : Input R B n) (Z : Light B n)
    (c : Code n) : Scarce n D.space (test R B c) := by
  rcases c with (⟨a,j⟩|⟨a,b,j⟩|⟨a,b,j,M⟩|⟨a,b,l⟩)
  · exact Scarce.guard fun hj ↦ D.hits X Z (by simp) hj _
      (trimmed_stable R B a) (fun A _ ↦ trimmed_small R B A a)
  · exact Scarce.guard fun hj ↦ D.hits X Z (pair_card a b) hj _
      (common_stable R a b) (fun _ h ↦ Z.small (X.common_card h.1 a b))
  · refine Scarce.guard fun hj ↦ D.near X Z (pair_card a b) hj
      (fun A ↦ label (common R A a b) n '' M) ?_
    intro A A' h
    dsimp
    rw [show common R A a b = common R A' a b from common_stable R a b A A' h]
  refine D.frequent X Z (pair_card a b) (fun A ↦ label (common R A a b) n l) ?_
  intro A A' h
  dsimp
  rw [show common R A a b = common R A' a b from common_stable R a b A A' h]

lemma Seed.safe (D : Seed R B n) (X : Input R B n) (Z : Light B n) :
    ∃ A ∈ D.space, ∀ c : Code n, ¬ test R B c A := by
  by_contra! h
  have he : {A ∈ D.space | ∃ c : Code n, test R B c A} = D.space :=
    Set.ext fun A ↦ ⟨fun h ↦ h.1,fun hc ↦ ⟨hc,h A hc⟩⟩
  have hh := scarce_family (test R B) (D.scarce X Z)
  rw [he] at hh
  exact (Nat.mul_lt_mul_of_pos_right (code_card (by have := Z.big; omega : 100 ≤ n))
    ((ncard_pos (Set.toFinite _)).mpr ⟨_,D.mem⟩)).not_ge hh

end Rota.Delta.Pave
