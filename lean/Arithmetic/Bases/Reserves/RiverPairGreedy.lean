import Arithmetic.Bases.Reserves.RiverPairDef
/-!
# Common greedy prefix for a pair of alternatives
-/
noncomputable section
namespace Rota.Girth.River.Pair
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
    {n m : ℕ} {u v x y : α} {i j l : ι} {U S Q : Set α} {w : α → ℝ}


def Order (i j : ι) (σ : Fin m → ι) :=
  Function.Injective σ ∧ ∀ a, σ a ∈ other i j

structure Prefix (M : Matroid α) (c : α → ι) (u v : α) (w : α → ℝ)
    (σ : Fin m → ι) (Q : Set α) (k : ℕ) : Prop where
  card : Q.ncard = k
  independent : M.Indep ({u,v} ∪ Q)
  color : InjOn c Q
  early : ∀ x ∈ Q, ∃ a : Fin m, a.val < k ∧ c x = σ a
  hit : ∀ a : Fin m, a.val < k → ∀ t,
    a.val + gap M c (level w t) (σ a) < residual M u v (level w t) →
      ∃ x ∈ Q, c x = σ a ∧ x ∈ level w t

variable {σ : Fin m → ι} {k : ℕ}

omit [Fintype ι] [Fintype α] in
lemma Prefix.misses (hp : Prefix M c u v w σ Q k) (hs : Order i j σ) :
    ∀ x ∈ Q, c x ≠ i ∧ c x ≠ j := by
  intro x hx
  obtain ⟨a,_,he⟩ := hp.early x hx
  rw [he]
  exact hs.2 a

omit [Fintype ι] in
lemma Prefix.rank (hp : Prefix M c u v w σ Q k) (hs : Order i j σ)
    (hu : c u = i) (hv : c v = i) (hne : u ≠ v) :
    rk M ({u,v} ∪ Q) = k + 2 := by
  have ha : u ∉ Q := fun hx ↦ (hp.misses hs u hx).1 hu
  have hb : v ∉ Q := fun hx ↦ (hp.misses hs v hx).1 hv
  have hc : u ∉ insert v Q := by simp [ha,hne]
  rw [rk_of_indep hp.independent,insert_union,singleton_union,
    ncard_insert_of_notMem hc, ncard_insert_of_notMem hb,hp.card]

lemma Data.step_hit (h : Data M c n) (hp : Prefix M c u v w σ Q k)
    (hs : Order i j σ) (hu : c u = i) (hv : c v = i) (hne : u ≠ v)
    (high : ∀ y : α, c y = l → y ∉ M.closure ({u,v} ∪ Q) → w y ≤ w x)
    (t : ℝ) (hlt : k + gap M c (level w t) l < residual M u v (level w t)) :
    x ∈ level w t := by
  change t ≤ w x
  by_contra! h0
  let I := {u,v} ∪ Q
  have he : {u,v} ∪ (fiber c l ∩ level w t) ⊆ M.closure I := by
    apply union_subset
    · exact subset_union_left.trans (M.subset_closure I (fun y _ ↦ h.every y))
    intro y hy
    by_contra hy'
    exact h0.not_ge (le_trans hy.2 (high y hy.1 hy'))
  have hh := rk_mono M he
  have hi : rk M I = k + 2 := hp.rank hs hu hv hne
  rw [rk_closure, hi] at hh
  have := h.floor l u v (level w t)
  unfold residual at hlt
  omega

lemma Data.prefix (h : Data M c n) (hm : m + 2 = n)
    (hu : c u = i) (hv : c v = i) (hne : u ≠ v) (w : α → ℝ)
    (hs : Order i j σ) (k : ℕ) (hk : k ≤ m) :
    ∃ Q, Prefix M c u v w σ Q k := by
  induction k with
  | zero =>
    refine ⟨∅, by simp, ?_, injOn_empty _, ?_, ?_⟩
    · simpa using h.large hu hv
    · simp
    · simp
  | succ k ih =>
    have hkm : k < m := hk
    obtain ⟨Q,hp⟩ := ih hkm.le
    let a : Fin m := ⟨k,hkm⟩
    let I := {u,v} ∪ Q
    have hr : rk M I = k + 2 := hp.rank hs hu hv hne
    obtain ⟨x,hx,hout,high⟩ := h.select w (σ a) (S := I) (by omega)
    have hni : x ∉ I := fun hx ↦ hout (M.mem_closure_of_mem hx (fun y _ ↦ h.every y))
    have hnq : x ∉ Q := fun hx ↦ hni (Or.inr hx)
    refine ⟨insert x Q,?_,?_,?_,?_,?_⟩
    · rw [ncard_insert_of_notMem hnq,hp.card]
    · rw [union_insert]
      exact (hp.independent.insert_indep_iff_of_notMem hni).mpr ⟨h.every x,hout⟩
    · apply inject_add hp.color
      intro y hy he
      obtain ⟨b,hb,hby⟩ := hp.early y hy
      have hba : b = a := hs.1 (hby.symm.trans (he.trans hx))
      exact lt_irrefl k (by simpa only [hba, a] using hb)
    · rintro y (rfl|hy)
      · exact ⟨a, Nat.lt_succ_self _, hx⟩
      obtain ⟨b,hb,hby⟩ := hp.early y hy
      exact ⟨b,Nat.lt_succ_of_lt hb,hby⟩
    intro b hb t hlt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hb'|hb'
    · obtain ⟨y,hy,hby,hyt⟩ := hp.hit b hb' t hlt
      exact ⟨y,mem_insert_of_mem _ hy,hby,hyt⟩
    have he : b = a := Fin.ext hb'
    subst b
    exact ⟨x,mem_insert x _,hx,h.step_hit hp hs hu hv hne high t hlt⟩

end Rota.Girth.River.Pair
