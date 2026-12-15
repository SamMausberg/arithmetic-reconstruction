import Arithmetic.Bases.Packing.RotaChargeCounters

/-! Maintaining the two potentials and deducing an individual counter bound. -/
noncomputable section
namespace Rota.Charge
open Matroid Girth Path Partial
open scoped Classical
variable {α ι : Type*} {M : Matroid α} {A B T E : Set α} {x : α}
open Finset
variable [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  {c b : α → ι} {f : α} {R R' : Finset α} {P U : ι ⊕ α → Finset (ι ⊕ α)}
  {t v m : ℕ} {n : ι → ℕ} {j k : ι}


lemma Control.advance (C : Control M T b f R U t n)
    (L : Ledger (tag T c) (name b) f R P U) (hrow : ∀ i, (cells T c i).ncard ≤ t)
    (hb : ∀ i, M.IsBase (fiber b i)) (h : Chosen M T c b f R P n x j) (hr : R ⊆ R')
    (hin : x ∈ M.closure (base b f R' j)) :
    ∃ n', Control M T b f R' (extend U (.inl j) (tag T c x)) t n' := by
  by_cases ht : x ∈ T
  · refine ⟨counter n j,?_,?_,h.column_step hr hb ht hin L hrow C⟩
    · intro k
      by_cases he : k = j
      · subst k
        rw [counter_self,extend,if_pos rfl]
        have hc : (paid (insert (tag T c x) (U (.inl j)))).card ≤
            (paid (U (.inl j))).card + 1 := by
          simp only [paid,filter_insert]
          split
          · exact card_insert_le _ _
          · omega
        exact hc.trans (Nat.add_le_add_right (C.charges _) 1)
      rw [extend,if_neg (show (Sum.inl k : ι ⊕ α) ≠ .inl j by simpa using he),
        counter_other _ he]
      exact C.charges k
    rw [counter_total]
    have hp := (h.quiet ht).pay_total hr hb ht h.legal.1 hin
    have hc := C.total
    omega
  refine ⟨n,?_,?_,?_⟩
  · intro k
    by_cases he : k = j
    · subst k
      rw [extend,if_pos rfl]
      simpa [paid,filter_insert,tag,ht] using C.charges j
    rw [extend,if_neg (show (Sum.inl k : ι ⊕ α) ≠ .inl j by simpa using he)]
    exact C.charges k
  · exact (Nat.add_le_add_left (due_mono M T (free_mono T hr)) _).trans
      (C.total.trans (Nat.add_le_add_right (Set.ncard_le_ncard (used_mono T hr)) _))
  intro l
  exact le_trans (sum_le_sum fun _ _ => local_decreasing hr rfl le_rfl) (C.compare l)

lemma Control.individual (C : Control M T b f R U t n) (j : ι) :
    (Fintype.card ι - ((t-1)+t)) * n j ≤
      Fintype.card ι + 2*T.ncard + rk M T := by
  have hj (k : ι) : n j ≤ n k + 1 + localCost M T b f R n j k := by
    unfold localCost
    omega
  have hu := sum_le_sum (s := univ) fun k _ => hj k
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,sum_const,card_univ,
    smul_eq_mul,mul_one] at hu
  have hm : (used R T).ncard ≤ T.ncard := Set.ncard_le_ncard Set.inter_subset_right
  have h₁ := C.total
  have h₂ := C.compare j
  rw [Nat.sub_mul]
  omega

structure Range (M : Matroid α) (T : Set α) (m t v q : ℕ) : Prop where
  total : m + 2*T.ncard + rk M T < (m-((t-1)+t))*(q+1)
  enough : v + q + ((t-1)+t) ≤ m

lemma Control.bound {q : ℕ} (C : Control M T b f R U t n)
    (hw : Range M T (Fintype.card ι) t v q) (j : ι) : n j ≤ q := by
  by_contra! h
  exact hw.total.not_ge ((Nat.mul_le_mul_left _ h).trans (C.individual j))

end Rota.Charge
