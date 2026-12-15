import Arithmetic.Bases.RepeatedPoints.RotaFullRectCount

/-! Large disjoint lists of offers, obtained from the spread inequalities. -/
noncomputable section
namespace Rota.Girth.Rect
open Set Matroid Pivot Route
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V B : ι → ι → α} {P Q : ι → ι → Prop} {n d b : ℕ}
    {i j k l m a r s t : ι} {S T E A C : Set ι} {H Δ : Set α} {x y z : α}
    {o : Option ι}

variable [Fintype α] [Fintype ι]

def possible (M : Matroid α) (X : ι → ι → α) (A C : Set ι) (j : ι) (o : Option ι) :
    Set (ι × ι) :=
  {u | u.1 ∈ A ∧ u.2 ∈ C ∧ X u.1 u.2 ∉ screen M X j o}

variable {K : Set (Option ι)}

lemma marked_rank (hM : M.E = univ) (hr : rk M univ = n) (hX : Layout c X)
    (hi : Fintype.card ι = n) (hK : K ⊆ {o | marked M X P Δ j o}) :
    rk M (meet M X j K) + K.ncard ≤ n := by
  generalize hm : K.ncard = m
  induction m generalizing K with
  | zero =>
    exact (rk_mono M (Set.subset_univ _)).trans_eq hr
  | succ m ih =>
    by_cases hex : ∃ i, some i ∈ K
    · obtain ⟨i,hiK⟩ := hex
      let D := K \ {some i}
      have hD : D.ncard = m := by
        unfold D
        rw [Set.ncard_diff_singleton_of_mem hiK,hm,Nat.succ_sub_one]
      have h₁ := ih (K:=D) (Set.diff_subset.trans hK) hD
      have h₂ : meet M X j K ⊂ meet M X j D := by
        refine ⟨fun x hx o ho => hx o ho.1,?_⟩
        intro hsub
        have ha : X i j ∈ meet M X j D := mem_meet hM hX (fun h => h.2 rfl)
        exact (hK hiK).1.2 (hsub ha _ hiK)
      have := rk_strict_of_closed hM (meet_closed hM) h₂
      omega
    · have hne : K.Nonempty := (Set.ncard_pos (Set.toFinite K)).mp (by omega)
      have he : K = {none} := by
        refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne,?_⟩
        rintro (_|i) hi
        · rfl
        exact (hex ⟨i,hi⟩).elim
      have hd : ¬ M.IsBase (col X j) := (hK (show none ∈ K by simp [he])).1
      have hh := defect_rank hM hr hX hi hd
      rw [he,Set.ncard_singleton] at hm
      rw [he,meet_singleton,screen,rk_closure]
      omega

namespace Room

variable (h : Room M c p P B Δ A C n d b)
include h

lemma demands (hX : Layout c X) (hf : fixes B P X) (hc : Clean p X) (hj : j ∈ C)
    (hK : K ⊆ {o | marked M X P Δ j o}) : K.ncard ≤ 10*d := by
  let D := {i | ¬ flexible M X Δ j i}
  have hsub : K ⊆ insert none (some '' D) := by
    rintro (_|i) hi
    · exact Or.inl rfl
    have hm := hK hi
    exact Or.inr ⟨i,fun he ↦ he.elim hm.1.2 hm.2,rfl⟩
  have he := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
  have h₁ : (some '' D).ncard ≤ D.ncard := Set.ncard_image_le
  have h₂ : D.ncard ≤ 5*d := h.nonflex_count hX hf hc hj
  have := h.pos
  omega

lemma hall (hX : Layout c X) (hf : fixes B P X) (hc : Clean p X)
    (hK : K ⊆ {o | marked M X P Δ j o}) :
    1000003*b*K.ncard ≤ {a | ∃ o ∈ K, a ∈ possible M X A C j o}.ncard := by
  by_cases h₀ : K.ncard = 0
  · rw [h₀,mul_zero]; exact Nat.zero_le _
  obtain ⟨o,ho⟩ := (Set.ncard_pos (Set.toFinite K)).mp (Nat.pos_of_ne_zero h₀)
  have hj := h.marked_mem hf (hK ho)
  let H := meet M X j K
  have hfull (i : ι) (hp : P i j) : B i j ∈ H := by
    rw [← hf i j hp]
    exact mem_meet h.ground hX (fun hi ↦ (hK hi).1.1 hp)
  have hcut : rk M H + K.ncard ≤ n := marked_rank h.ground h.rank hX h.rows hK
  have hsize : K.ncard ≤ min (10*d) (n - rk M H) :=
    le_min (h.demands hX hf hc hj hK) (by omega)
  have hu : 1000003*b*K.ncard ≤ (Δ \ H).ncard :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right b (by decide : 1000003 ≤ 10^8)) hsize).trans
      (h.supply j hj H hfull)
  have hsub : Δ \ H ⊆ Function.uncurry X ''
      {a | ∃ o ∈ K, a ∈ possible M X A C j o} := by
    intro x hx
    obtain ⟨⟨i,l⟩,rfl⟩ := hX.1.2 x
    obtain ⟨hi,hl⟩ := (h.live hX hf i l).mp hx.1
    have hout : ¬ ∀ o ∈ K, X i l ∈ screen M X j o := hx.2
    push Not at hout
    obtain ⟨q,hq,hout⟩ := hout
    exact ⟨(i,l),⟨q,hq,hi,hl,hout⟩,rfl⟩
  exact hu.trans ((Set.ncard_le_ncard hsub).trans Set.ncard_image_le)

omit [Fintype α] in
lemma trim (hX : Layout c X) (hf : fixes B P X) {L : Set (ι × ι)}
    (he : L.ncard = 1000003*b) (hL : L ⊆ possible M X A C j o) :
    1000002*b ≤ {u ∈ L | p (X u.1 u.2) ∉ seen p X j}.ncard := by
  let D := {u ∈ L | p (X u.1 u.2) ∈ seen p X j}
  have hd : D.ncard ≤ b := by
    cases o with
    | none =>
      have he : D = ∅ := Set.eq_empty_of_forall_notMem
        (fun u hu ↦ h.not_seen (hL hu.1).2.2 hu.2)
      simp [he]
    | some k =>
      have hs {u : ι × ι} (hu : u ∈ D) : p (X u.1 u.2) = p (X k j) := by
        obtain ⟨t,ht⟩ := hu.2
        by_cases he : t = k
        · subst t
          exact ht.symm
        exact ((hL hu.1).2.2 (h.closure_alias ht.symm (mem_rest hX he _))).elim
      have hinj : Set.InjOn Prod.fst D := by
        rintro ⟨i,l⟩ hu ⟨i',l'⟩ hv e
        change i = i' at e
        subst i'
        have he := h.inj hX hf i (hL hu.1).1 (hL hu.1).2.1 (hL hv.1).2.1
          ((hs hu).trans (hs hv).symm)
        exact Prod.ext rfl he
      exact (Set.ncard_le_ncard_of_injOn Prod.fst (t := C)
        (fun _ hu ↦ h.subset (hL hu.1).1) hinj).trans_eq h.cols
  have hsub : L \ D ⊆ {u ∈ L | p (X u.1 u.2) ∉ seen p X j} :=
    fun _ hu ↦ ⟨hu.1,fun h ↦ hu.2 ⟨hu.1,h⟩⟩
  exact le_trans (by have := Set.ncard_le_ncard_diff_add_ncard L D; omega)
    (Set.ncard_le_ncard hsub)

theorem lists (hX : Layout c X) (hf : fixes B P X) (hc : Clean p X) :
    ∃ L : ι → Option ι → Set (ι × ι),
      (∀ j o, marked M X P Δ j o → 1000002*b ≤ (L j o).ncard ∧
        ∀ i l, (i,l) ∈ L j o → i ∈ A ∧ l ∈ C ∧ X i l ∉ screen M X j o ∧
          p (X i l) ∉ seen p X j) ∧
      ∀ j k k', marked M X P Δ j k → marked M X P Δ j k' → k ≠ k' →
        Disjoint (L j k) (L j k') := by
  choose L hL hd using fun j ↦ quota {o | marked M X P Δ j o}
    (possible M X A C j) (1000003*b) (fun _ hK ↦ h.hall hX hf hc hK)
  refine ⟨fun j o ↦ {u ∈ L j o | p (X u.1 u.2) ∉ seen p X j},?_,?_⟩
  · intro j o hm
    refine ⟨h.trim hX hf (hL j o hm).1 (hL j o hm).2,?_⟩
    intro i l hu
    obtain ⟨hi,hl,ho⟩ := (hL j o hm).2 hu.1
    exact ⟨hi,hl,ho,hu.2⟩
  exact fun j k k' hk hk' hne ↦ (hd j k hk k' hk' hne).mono
    (fun _ h ↦ h.1) (fun _ h ↦ h.1)

end Room
end Rota.Girth.Rect
