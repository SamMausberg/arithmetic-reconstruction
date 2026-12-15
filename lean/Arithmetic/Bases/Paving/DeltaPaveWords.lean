import Arithmetic.Bases.Paving.DeltaPaveCounting

/-! Bounds for disjoint pairs in four-letter words on three symbols per coordinate. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave
namespace Words

variable {ι α : Type*} {C : Set (ι → α)} {U : ι → Set α} {d : ℕ}
    {u v w : ι → α} {P : Set ι}

def agree (u v : ι → α) := {i | u i = v i}

def nbr (C : Set (ι → α)) (u : ι → α) := {v ∈ C | ∀ i, v i ≠ u i}

def edges (C : Set (ι → α)) := {p : (ι → α) × (ι → α) | p.1 ∈ C ∧ p.2 ∈ nbr C p.1}

variable [Fintype ι] [Fintype α]

structure Model (C : Set (ι → α)) (U : ι → Set α) (d : ℕ) : Prop where
  four : Fintype.card ι = 4
  lim : ∀ i, (U i).ncard = 3
  entry : ∀ f ∈ C, ∀ i, f i ∈ U i
  bound : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → (agree f g).ncard < d

namespace Model
variable (X : Model C U d)
include X

omit [Fintype α] in
lemma determine (hu : u ∈ C) (hv : v ∈ C) (hp : P.ncard = d) (he : P ⊆ agree u v) :
    u = v := by
  by_contra h
  have := X.bound u hu v hv h
  have := ncard_le_ncard he
  omega

lemma card (hd : d ≤ 4) : C.ncard ≤ 3^d := by
  obtain ⟨P,_,hp⟩ := exists_subset_card_eq
    (show d ≤ (univ : Set ι).ncard by rw [ncard_univ,Nat.card_eq_fintype_card,X.four]; exact hd)
  rw [← hp]
  exact projected P U (fun i _ ↦ (X.lim i).le) (fun f hf i _ ↦ X.entry f hf i)
    (fun _ hf _ hg he ↦ X.determine hf hg hp he)

omit [Fintype α] in
lemma binary (hu : u ∈ C) (i : ι) : (U i \ {u i}).ncard = 2 := by
  rw [ncard_diff_singleton_of_mem (X.entry u hu i),X.lim]

lemma projection (hu : u ∈ C) (hp : P.ncard = d) {V : Set (ι → α)}
    (hc : V ⊆ C) (hv : ∀ v ∈ V, ∀ i ∈ P, v i ≠ u i) :
    V.ncard ≤ 2^d := by
  rw [← hp]
  exact projected P (fun i ↦ U i \ {u i}) (fun i _ ↦ (X.binary hu i).le)
    (fun f hf i hi ↦ ⟨X.entry f (hc hf) i,hv f hf i hi⟩)
    (fun _ hf _ hg he ↦ X.determine (hc hf) (hc hg) hp he)

end Model

lemma three {τ : Type*} [Fintype τ] {S : Set τ} (h : 3 ≤ S.ncard) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a,ha⟩ := nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  have := ncard_diff_singleton_add_one ha
  obtain ⟨b,hb,c,hc,hbc⟩ := two_members (by omega : 2 ≤ (S \ {a}).ncard)
  exact ⟨a,ha,b,hb.1,c,hc.1,fun e ↦ hb.2 e.symm,fun e ↦ hc.2 e.symm,hbc⟩

omit [Fintype α] in
lemma binary_match {T : Set α} (ht : T.ncard = 2) {a b c : α}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
    a = b ∨ a = c ∨ b = c := by
  obtain ⟨x,y,_,rfl⟩ := ncard_eq_two.mp ht
  simp only [mem_insert_iff,mem_singleton_iff] at ha hb hc
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> simp

namespace Model
variable (X : Model C U 2)
include X

lemma deg2 (hu : u ∈ C) : (nbr C u).ncard ≤ 2 := by
  by_contra! h
  obtain ⟨f,hf,g,hg,k,hk,hfg,hfk,hgk⟩ := three h
  have hs : univ ⊆ agree f g ∪ agree f k ∪ agree g k := by
    intro i _
    have hi (v : ι → α) (hv : v ∈ nbr C u) : v i ∈ U i \ {u i} :=
      ⟨X.entry v hv.1 i,hv.2 i⟩
    rcases binary_match (X.binary hu i) (hi f hf) (hi g hg) (hi k hk) with he|he|he
    · exact .inl (.inl he)
    · exact .inl (.inr he)
    exact .inr he
  have ht := ncard_le_ncard hs
  rw [ncard_univ,Nat.card_eq_fintype_card,X.four] at ht
  have := ncard_union_le (agree f g) (agree f k)
  have := ncard_union_le (agree f g ∪ agree f k) (agree g k)
  have := X.bound f hf.1 g hg.1 hfg
  have := X.bound f hf.1 k hk.1 hfk
  have := X.bound g hg.1 k hk.1 hgk
  omega

lemma edges2 : (edges C).ncard ≤ 18 :=
  (pair_bound C (nbr C) (fun _ hu ↦ X.deg2 hu)).trans
    (Nat.mul_le_mul_right _ (X.card (by decide)))

end Model

def zone (C : Set (ι → α)) (u : ι → α) (P : Set ι) := {v ∈ C | agree v u = P}

namespace Model
variable (X : Model C U 3)
include X

lemma one (hu : u ∈ C) (hp : P.ncard = 1) :
    (zone C u P).ncard + (nbr C u).ncard ≤ 8 := by
  have hs : Disjoint (zone C u P) (nbr C u) := by
    obtain ⟨i,hi⟩ := nonempty_of_ncard_ne_zero (hp.trans_ne (by decide))
    exact disjoint_left.mpr fun _ hv hn ↦ hn.2 i (show i ∈ agree _ u by rw [hv.2]; exact hi)
  rw [← ncard_union_eq hs]
  have hc : (univ \ P).ncard = 3 := by
    rw [ncard_diff (subset_univ _),ncard_univ,Nat.card_eq_fintype_card,X.four,hp]
  refine X.projection hu hc (union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)) ?_
  rintro v (hv|hn) i hi
  · exact fun e ↦ hi.2 (hv.2 ▸ (show i ∈ agree v u from e))
  exact hn.2 i

lemma two (hu : u ∈ C) (hp : P.ncard = 2) : (zone C u P).ncard ≤ 2 := by
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_ncard_lt_ncard
    (show P.ncard < (univ : Set ι).ncard by
      rw [ncard_univ,Nat.card_eq_fintype_card,X.four,hp]; decide)
  rw [← X.binary hu i]
  refine ncard_le_ncard_of_injOn (fun v ↦ v i) ?_ ?_
  · rintro v ⟨hv,he⟩
    exact ⟨X.entry v hv i,fun hh ↦ hi (he ▸ (show i ∈ agree v u from hh))⟩
  rintro f ⟨hf,he⟩ g ⟨hg,he'⟩ h
  refine X.determine hf hg (show (insert i P).ncard = 3 by
    rw [ncard_insert_of_notMem hi,hp]) ?_
  rintro r (rfl|hr)
  · exact h
  have hh : r ∈ agree f u := he.symm ▸ hr
  have hk : r ∈ agree g u := he'.symm ▸ hr
  exact (show f r = u r from hh).trans (show g r = u r from hk).symm

lemma deg3 (hu : u ∈ C) : C.ncard + 3*(nbr C u).ncard ≤ 45 := by
  let T (s : ℕ) := {v ∈ C | (agree v u).ncard = s}
  have hh (s b : ℕ) (h : ∀ P : Set ι, P.ncard = s → (zone C u P).ncard ≤ b) :
      (T s).ncard ≤ Nat.choose 4 s * b := by
    rw [show Nat.choose 4 s = (subsets (univ : Set ι) s).ncard by
      rw [subsets_card,ncard_univ,Nat.card_eq_fintype_card,X.four]]
    exact count_cover _ (zone C u) (fun v hv ↦
      ⟨agree v u,⟨subset_univ _,hv.2⟩,hv.1,rfl⟩) (fun _ hp ↦ h _ hp.2)
  have hv : (nbr C u).ncard ≤ 8 := by
    obtain ⟨P,_,hp⟩ := exists_subset_card_eq (show 1 ≤ (univ : Set ι).ncard by
      rw [ncard_univ,Nat.card_eq_fintype_card,X.four]; decide)
    exact (Nat.le_add_left _ _).trans (X.one hu hp)
  have ht : (T 1).ncard ≤ 4 * (8-(nbr C u).ncard) :=
    hh 1 _ (fun P hp ↦ Nat.le_sub_of_add_le (X.one hu hp))
  have ht' : (T 2).ncard ≤ 12 := hh 2 2 (fun _ hp ↦ X.two hu hp)
  have hs : C ⊆ insert u (nbr C u ∪ T 1 ∪ T 2) := by
    intro v h
    by_cases he : v = u
    · exact .inl he
    have hn := X.bound v h u hu he
    by_cases h₂ : (agree v u).ncard = 2
    · exact .inr (.inr ⟨h,h₂⟩)
    by_cases h₁ : (agree v u).ncard = 1
    · exact .inr (.inl (.inr ⟨h,h₁⟩))
    refine .inr (.inl (.inl ⟨h,?_⟩))
    intro i hi
    have := (ncard_pos (Set.toFinite (agree v u))).mpr ⟨i,hi⟩
    omega
  have := (ncard_le_ncard hs).trans (ncard_insert_le _ _)
  have := ncard_union_le (nbr C u) (T 1)
  have := ncard_union_le (nbr C u ∪ T 1) (T 2)
  omega

lemma edges3 : (edges C).ncard ≤ 169 := by
  by_cases hc : C.Nonempty
  · obtain ⟨u,hu,hm⟩ := Set.Finite.exists_maximalFor (fun u ↦ (nbr C u).ncard)
      C (Set.toFinite _) hc
    have hh : (edges C).ncard ≤ C.ncard * (nbr C u).ncard :=
      pair_bound C (nbr C) fun _ hv ↦ le_of_not_gt fun h ↦ h.not_ge (hm hv h.le)
    have hp := Nat.mul_le_mul_right (nbr C u).ncard (X.deg3 hu)
    nlinarith [sq_nonneg (2*((nbr C u).ncard : ℤ) - 15)]
  rw [not_nonempty_iff_eq_empty.mp hc]
  simp [edges]

end Model
end Words
end Rota.Delta.Pave
