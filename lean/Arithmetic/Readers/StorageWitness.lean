import Arithmetic.Readers.StorageKraft
import Arithmetic.Readers.StorageDynamic

/-!
Joint realizability of any two answers agreeing on their pair data.
A cell used by both readers on a common pair answer has a forced value.
This constructs the tests with complementary costs.
-/
noncomputable section
open Real Module
open scoped Classical
namespace ExactStorage

variable {K V C : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B G : Submodule K V} {s : V → C → K} {T U : V → C → Option K}

def claims (G : Submodule K V) (T : V → C → Option K) (c : C) (x : V) (a : K) :=
  ∃ y : V, y-x ∈ G ∧ T y c = some a

lemma claims_here (G : Submodule K V) {x : V} {a : K} {c : C} (h : T x c = some a) :
    claims G T c x a := ⟨x, by simp, h⟩

lemma claims_fixed (G : Submodule K V) (T : V → C → Option K) (c : C) :
    Fixed G (claims G T c) := by
  intro x y h
  funext a
  apply propext
  constructor
  · rintro ⟨z,hz,p⟩
    exact ⟨z,by simpa using G.add_mem hz h,p⟩
  · rintro ⟨z,hz,p⟩
    exact ⟨z,by simpa [sub_sub_sub_cancel_right] using G.sub_mem hz h,p⟩

lemma common_input {x y : V} (h : x-y ∈ A ⊔ B) :
    ∃ z, x-z ∈ A ∧ z-y ∈ B := by
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp h
  refine ⟨y+v, ?_, by simpa using hv⟩
  rw [←sub_sub, ←e, add_sub_cancel_right]
  exact hu

lemma Private.common_letter (P : Private A s T) (Q : Private B s U)
    {x : V} {a b : K} {c : C}
    (ha : claims (A ⊔ B) T c x a) (hb : claims (A ⊔ B) U c x b) :
    a = b := by
  obtain ⟨u,hu,ea⟩ := ha
  obtain ⟨v,hv,eb⟩ := hb
  have h : u-v ∈ A ⊔ B := by
    simpa [sub_sub_sub_cancel_right] using (A ⊔ B).sub_mem hu hv
  obtain ⟨z,hz,kz⟩ := common_input h
  rw [P.fixed u z hz] at ea
  rw [←Q.fixed z v kz] at eb
  exact (P.realizes z c a ea).symm.trans (Q.realizes z c b eb)

/-- A choice is made only when each endpoint has at least one admissible
letter. The common-letter lemma then makes the choice unique. -/
def test (p q : K → Prop) : Rule K :=
  if h : ∃ a, p a then
    if ∃ b, q b then some (some h.choose) else some none
  else none

def instruction (A B : Submodule K V) (T U : V → C → Option K) (c : C) (x : V) :=
  test (claims (A ⊔ B) T c x) (claims (A ⊔ B) U c x)

omit [Field K] in
lemma test_fee (p q : K → Prop) : fee (test p q) + fee (test q p) ≤ 2 := by
  by_cases a : ∃ x, p x <;> by_cases b : ∃ x, q x <;> norm_num [test,fee,a,b]

lemma instruction_fixed (A B : Submodule K V) (T U : V → C → Option K) (c : C) :
    Fixed (A ⊔ B) (instruction A B T U c) := by
  intro x y h
  unfold instruction
  rw [claims_fixed _ T c x y h,claims_fixed _ U c x y h]

omit [Field K] [AddCommGroup V] [Module K V] in
lemma hit_some {x : V} {a : K} {c : C} (h : hit T c a x ≠ 0) : T x c = some a := by
  by_contra p
  exact h (by simp [hit,p])

lemma Private.respects (P : Private A s T) (Q : Private B s U) (c : C) :
    Respects (hit T c) (instruction A B T U c) := by
  intro x a ha
  have h := claims_here (A ⊔ B) (hit_some ha)
  have p : ∃ b, claims (A ⊔ B) T c x b := ⟨a,h⟩
  unfold instruction test
  rw [dif_pos p]
  by_cases t : ∃ b, claims (A ⊔ B) U c x b
  · rw [if_pos t]
    have e : p.choose = a :=
      (P.common_letter Q p.choose_spec t.choose_spec).trans (P.common_letter Q h t.choose_spec).symm
    exact Or.inr (by rw [e])
  · rw [if_neg t]
    exact Or.inl rfl

variable [Fintype V]

/-- Expected cost on the chosen coarser observation H. -/
def edge (H A B : Submodule K V) (T U : V → C → Option K) (c : C) :=
  cost H (instruction A B T U c)

lemma edge_nonneg (H A B : Submodule K V) (T U : V → C → Option K) (c : C) (x : V) :
    0 ≤ edge H A B T U c x := av_nonneg (fun _ => fee_nonneg _) _ _

lemma edge_complement (H A B : Submodule K V) (T U : V → C → Option K) (c : C) (x : V) :
    edge H A B T U c x + edge H B A U T c x ≤ 2 := by
  unfold edge cost instruction
  rw [sup_comm B A, ←av_add]
  exact (av_mono (g := fun _ => 2) (fun y => test_fee _ _) H x).trans_eq (av_const H 2 x)

variable [Fintype K]

lemma alphabet_log_pos (K : Type*) [Field K] [Fintype K] :
    0 < log (Fintype.card K) := log_pos (by exact_mod_cast (Fintype.one_lt_card (α := K)))

/-- A meeting with a possible visitor fixes the letter on every finer class. -/
lemma Private.forced (P : Private A s T) (Q : Private B s U) (h : G ≤ A ⊔ B)
    {x : V} {a : K} {c : C} (ha : claims (A ⊔ B) U c x a) :
    hcond G (hit T c) x = 0 := by
  apply ent_single a
  intro b hb
  unfold law
  rw [av_congr (g := fun _ => 0) x, av_const]
  intro y hy
  by_contra e
  exact hb (P.common_letter Q ⟨y,h hy,hit_some e⟩ ha)

lemma hcond_le (T : V → C → Option K) (G : Submodule K V) (c : C) (x : V) :
    hcond G (hit T c) x ≤ av G (seen T c) x * log (Fintype.card K) := by
  have h := ent_le_card (law_nonneg G (hit_nonneg T c) x)
  simp only [mass_law, sum_hit] at h
  exact h

lemma mean_hcond_le (T : V → C → Option K) (G : Submodule K V) (c : C) :
    mean (hcond G (hit T c)) ≤ mean (seen T c) * log (Fintype.card K) := by
  have h := mean_mono (hcond_le T G c)
  rw [mean_mul',mean_av] at h
  exact h

variable {D E : Submodule K V} {R S : V → C → Option K}

def incidence (A B D E : Submodule K V) (T : V → C → Option K) (c : C) :=
  mean (seen T c) * log (Fintype.card K) + mean (hcond (cross A B D E) (hit T c)) +
    2 * mean (hcond (pool A B D E) (hit T c))

/-- One ordered pair of readers, with the other two as candidates for
the second test. -/
theorem Private.incidence_bound (P : Private A s T) (Q : Private B s U)
    (J : Private D s R) (W : Private E s S) (c : C) :
    incidence A B D E T c ≤
      mean (fun x => edge (deep A B D E) A B T U c x *
        min (edge (deep A B D E) A D T R c x) (edge (deep A B D E) A E T S c x)) *
      log (Fintype.card K) := by
  have h := dynamic_cost (Fintype.one_lt_card (α := K)) (hit_nonneg T c) (hit_le T c)
    (instruction_fixed A B T U c) (instruction_fixed A D T R c) (instruction_fixed A E T S c)
    (P.respects Q c) (P.respects J c) (P.respects W c)
  simp only [charge,sum_hit] at h
  exact h

variable [Fintype C]

lemma separations_seen (h : Separates A T) :
    ((finrank K V : ℝ) - finrank K A) * log (Fintype.card K) ≤
      ∑ c, mean (seen T c) * log (Fintype.card K) := by
  have p := certificate_entropy h ⊤
  rw [finrank_top] at p
  exact p.trans (Finset.sum_le_sum fun c _ => mean_hcond_le T ⊤ c)

end ExactStorage
end
