import Arithmetic.Bases.Prefix.DeltaPartition
import Arithmetic.Bases.Prefix.DeltaRows

/-!
# Closure under addition of ranks

A layout keeps the labels of the exceptional rows, and records a regular
incidence relation between the columns and the *omitted* ordinary elements.
This form of a witness passes unchanged through complementary contractions.
-/
noncomputable section
open Set
namespace Rota.Delta

variable {α : Type*} {C D : Type} {k m n : ℕ}
  {R : Rank α} {B U V : Set α} {X P Q : Fin k → Set α}

structure Omissions (R : Rank α) (B : Set α) (X : Fin k → Set α) (C : Type) where
  extra : Fin k → C → α
  gap : C → Set α
  rows : ∀ a, range (extra a) = X a
  sub : ∀ i, gap i ⊆ B
  size : ∀ i, (gap i).ncard = k
  degree : ∀ b ∈ B, {i | b ∈ gap i}.ncard = k
  span : ∀ i, R ((B \ gap i) ∪ range (fun a => extra a i)) = R univ

def CanFill (R : Rank α) (B : Set α) (X : Fin k → Set α) (n : ℕ) :=
  ∃ C : Type, ∃ _ : Fintype C, Nat.card C = n ∧ Nonempty (Omissions R B X C)

def Supports (α : Type*) (k n : ℕ) : Prop :=
  ∀ (R : Rank α), R univ = n → ∀ (B : Set α), R.Base B →
    ∀ X : Fin k → Set α, (∀ a, R.Base (X a)) → CanFill R B X n

namespace Omissions

lemma lift (p : Omissions (R.over V) U P C)
    (hu : U ∪ V = B) (hd : Disjoint U V) (i : C) :
    R ((B \ p.gap i) ∪ range (fun a => p.extra a i)) = R univ := by
  have hh : V ∪ (U \ p.gap i) = B \ p.gap i := by
    rw [← hu]
    ext x
    simp only [mem_union,mem_diff]
    have he : x ∈ V → x ∉ p.gap i := fun hx hy => disjoint_right.mp hd hx (p.sub i hy)
    tauto
  have he := R.over_add V ((U \ p.gap i) ∪ range (fun a => p.extra a i))
  rw [p.span, R.over_univ, ← union_assoc,hh] at he
  exact he.symm

def join [Finite C] [Finite D] (p : Omissions (R.over V) U P C)
    (q : Omissions (R.over U) V Q D) (hu : U ∪ V = B) (hd : Disjoint U V)
    (hx : ∀ a, P a ∪ Q a = X a) : Omissions R B X (C ⊕ D) where
  extra a := Sum.elim (p.extra a) (q.extra a)
  gap := Sum.elim p.gap q.gap
  rows a := by rw [join_ranges,p.rows,q.rows,hx]
  sub := by
    rintro (i|j)
    · exact (p.sub i).trans (subset_union_left.trans hu.subset)
    · exact (q.sub j).trans (subset_union_right.trans hu.subset)
  size := by
    rintro (i|j)
    · exact p.size i
    · exact q.size j
  degree := by
    intro b hb
    rcases hu.symm.subset hb with hb | hb
    · have h : {i | b ∈ Sum.elim p.gap q.gap i} =
          (Sum.inl : C → C ⊕ D) '' {i | b ∈ p.gap i} := by
        ext i
        cases i with
        | inl i => simp
        | inr j => simp [show b ∉ q.gap j from fun h ↦ disjoint_left.mp hd hb (q.sub j h)]
      rw [h,ncard_image_of_injective _ Sum.inl_injective,p.degree _ hb]
    have h : {i | b ∈ Sum.elim p.gap q.gap i} =
          (Sum.inr : D → C ⊕ D) '' {j | b ∈ q.gap j} := by
      ext i
      cases i with
      | inl i => simp [show b ∉ p.gap i from fun h ↦ disjoint_right.mp hd hb (p.sub i h)]
      | inr j => simp
    rw [h,ncard_image_of_injective _ Sum.inr_injective,q.degree _ hb]
  span := by
    rintro (i|j)
    · exact p.lift hu hd i
    exact q.lift ((union_comm V U).trans hu) hd.symm j

end Omissions

lemma Supports.add [Finite α] (hm : Supports α k m) (hn : Supports α k n) :
    Supports α k (m+n) := by
  intro R hr B hb X hx
  have hc := (R.base_ncard hb).trans hr
  obtain ⟨U,hs,hu⟩ := Set.exists_subset_card_eq (show m ≤ B.ncard by omega)
  let V := B \ U
  have he : U ∪ V = B := union_diff_cancel hs
  have hd : Disjoint U V := disjoint_sdiff_right
  have hv := ncard_union_eq hd
  rw [he,hu,hc] at hv
  have bu := hb.complement he hd
  have bv := hb.complement ((union_comm V U).trans he) hd.symm
  choose P Q he' _ hp hq using fun a => R.partition_exchange hb (hx a) he hd
  obtain ⟨C,hC,hc',⟨p⟩⟩ := hm (R.over V) (((R.over V).base_ncard bu).symm.trans hu)
    U bu P hp
  obtain ⟨D,hD,hd',⟨q⟩⟩ := hn (R.over U)
    (((R.over U).base_ncard bv).symm.trans (show V.ncard = n by omega)) V bv Q hq
  letI : Fintype C := hC
  letI : Fintype D := hD
  exact ⟨C ⊕ D,inferInstance,by rw [Nat.card_sum,hc',hd'],⟨p.join q he hd he'⟩⟩

theorem Supports.all [Finite α] (hk : 0 < k)
    (h : ∀ r, k ≤ r → r < 2*k → Supports α k r) (hn : k ≤ n) :
    Supports α k n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 2*k
    · exact h n hn hs
    have ha := Supports.add (ih (n-k) (by omega) (by omega)) (h k le_rfl (by omega))
    rwa [Nat.sub_add_cancel hn] at ha

end Rota.Delta
