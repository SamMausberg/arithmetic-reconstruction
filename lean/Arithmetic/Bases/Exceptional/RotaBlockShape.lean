import Arithmetic.Bases.Exceptional.RotaBlockMinor
import Arithmetic.Bases.Arrays.RotaRegularColor

/-!
# Block assembly with any number of exceptional rows

The mask D(i) records those coordinate labels omitted from the repeated
basis rows of column i. A chosen subset of exceptional rows may have
their order fixed before the other rows are given.
-/
noncomputable section
namespace Rota.Block
open Matrix
open scoped Classical
variable {I J H K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

open Set
variable {P : Type*} [Fintype P] {known : P → Prop} {k : ℕ}

structure Mask (D : I → Set I) (k : ℕ) : Prop where
  size : ∀ i, (D i).ncard = k
  degree : ∀ j, {i | j ∈ D i}.ncard = k

def evalCol (A : Sq I K) (r : I) (v : I → K) : K := ∑ j, A j r * v j

def Test (D : I → Set I) (p : P → Equiv.Perm I) (X : P → Sq I K) : Prop :=
  ∀ i (v : I → K), (∀ j ∉ D i, v j = 0) →
    (∀ a, evalCol (X a) (p a i) v = 0) → v = 0

def Case (I K : Type*) [Fintype I] [DecidableEq I] [Field K] {P : Type*} [Fintype P]
    (known : P → Prop) : Prop :=
  ∀ X : P → Sq I K, (∀ a, (X a).det ≠ 0) →
    ∃ (D : I → Set I) (p : P → Equiv.Perm I), Mask D (Fintype.card P) ∧
      ∀ Y : P → Sq I K, (∀ a, (Y a).det ≠ 0) → (∀ a, known a → Y a = X a) →
        ∃ q : P → Equiv.Perm I, (∀ a, known a → q a = p a) ∧ Test D q Y

def join (D : I → Set I) (F : J → Set J) : I ⊕ J → Set (I ⊕ J) :=
  Sum.elim (fun i => Sum.inl '' D i) (fun j => Sum.inr '' F j)

variable {D : I → Set I} {F : J → Set J}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma Mask.joined (hD : Mask D k) (hF : Mask F k) : Mask (join D F) k := by
  constructor
  · rintro (i|j)
    · exact (ncard_image_of_injective _ Sum.inl_injective).trans (hD.size i)
    · exact (ncard_image_of_injective _ Sum.inr_injective).trans (hF.size j)
  rintro (i|j)
  · have he : {x | Sum.inl i ∈ join D F x} = Sum.inl '' {x | i ∈ D x} := by
      ext x
      cases x <;> simp [join]
    rw [he,ncard_image_of_injective _ Sum.inl_injective,hD.degree]
  have he : {x | Sum.inr j ∈ join D F x} = Sum.inr '' {x | j ∈ F x} := by
    ext x
    cases x <;> simp [join]
  rw [he,ncard_image_of_injective _ Sum.inr_injective,hF.degree]

def combine (p : P → Equiv.Perm (I ⊕ J)) (q : P → Equiv.Perm I)
    (r : P → Equiv.Perm J) (a : P) := (Equiv.sumCongr (q a) (r a)).trans (p a)

omit [Fintype P] [DecidableEq I] [DecidableEq J] in
theorem join_test {X : P → Sq (I ⊕ J) K} {p : P → Equiv.Perm (I ⊕ J)}
    {q : P → Equiv.Perm I} {r : P → Equiv.Perm J}
    (hx : Test D q (fun a => lo (X a) (p a))) (hy : Test F r (fun a => hi (X a) (p a))) :
    Test (join D F) (combine p q r) X := by
  rintro (i|i) v hv hz
  · have hv' (j : J) : v (.inr j) = 0 := hv _ (by simp [join])
    have he : (fun i : I => v (.inl i)) = 0 := by
      apply hx i
      · exact fun j hj => hv _ (by simpa [join])
      intro a
      have h := hz a
      rw [evalCol,Fintype.sum_sum_type] at h
      simpa only [evalCol,hv',mul_zero,Finset.sum_const_zero,add_zero,lo,combine,
        Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,submatrix_apply,Function.comp_apply] using h
    funext x
    cases x with
    | inl j => exact congrFun he j
    | inr j => exact hv' j
  have hv' (j : I) : v (.inl j) = 0 := hv _ (by simp [join])
  have he : (fun j : J => v (.inr j)) = 0 := by
    apply hy i
    · exact fun j hj => hv _ (by simpa [join])
    intro a
    have h := hz a
    rw [evalCol,Fintype.sum_sum_type] at h
    simpa only [evalCol,hv',mul_zero,Finset.sum_const_zero,zero_add,hi,combine,
      Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,submatrix_apply,Function.comp_apply] using h
  funext x
  cases x with
  | inl j => exact hv' j
  | inr j => exact congrFun he j

theorem Case.joined (h : Case I K known) (h' : Case J K known) : Case (I ⊕ J) K known := by
  intro X hx
  choose p hp using fun a => complementary (X a) (hx a)
  obtain ⟨D,q,hd,hq⟩ := h (fun a => lo (X a) (p a)) (fun a => (hp a).1)
  obtain ⟨F,r,hf,hr⟩ := h' (fun a => hi (X a) (p a)) (fun a => (hp a).2)
  refine ⟨join D F,combine p q r,hd.joined hf,?_⟩
  intro Y hy he
  have hs (a : P) : ∃ u : Equiv.Perm (I ⊕ J),
      (lo (Y a) u).det ≠ 0 ∧ (hi (Y a) u).det ≠ 0 ∧ (known a → u = p a) := by
    by_cases ha : known a
    · rw [he a ha]
      exact ⟨_,(hp a).1,(hp a).2,fun _ => rfl⟩
    obtain ⟨u,hu,hv⟩ := complementary (Y a) (hy a)
    exact ⟨u,hu,hv,fun hk => (ha hk).elim⟩
  choose u hu using hs
  obtain ⟨q',hq',hx'⟩ := hq (fun a => lo (Y a) (u a)) (fun a => (hu a).1)
    (fun a ha => by simp only [he a ha, (hu a).2.2 ha])
  obtain ⟨r',hr',hy'⟩ := hr (fun a => hi (Y a) (u a)) (fun a => (hu a).2.1)
    (fun a ha => by simp only [he a ha, (hu a).2.2 ha])
  refine ⟨combine u q' r',?_,join_test hx' hy'⟩
  intro a ha
  rw [combine,combine,hq' a ha,hr' a ha,(hu a).2.2 ha]

end Rota.Block
