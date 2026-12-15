import Arithmetic.Readers.StoragePolyRank

/-!
Splitting tight cuts and decreasing the target by one when there are
no nontrivial tight cuts. All ranks are integer valued.
-/
namespace ExactStorage.PolyRank
variable {E : Type*} [DecidableEq E]

def AllCuts (r q : PolyRank E) (s : Finset E) (k : ℕ) : Prop :=
  ∀ t ⊆ s, k ≤ r t + q (s \ t)

variable {r q : PolyRank E} {s t : Finset E} {k : ℕ}

lemma diff_diff (h : t ⊆ s) : s \ (s \ t) = t := by
  ext x
  simp only [Finset.mem_sdiff]
  have hx : x ∈ t → x ∈ s := fun ht => h ht
  tauto

lemma AllCuts.swap (h : AllCuts r q s k) : AllCuts q r s k := by
  intro u hu
  have b := h (s\u) Finset.sdiff_subset
  rw [diff_diff hu,Nat.add_comm] at b
  exact b

lemma AllCuts.nonloop (h : AllCuts r q s k) (p : 0 < k) :
    ∃ e ∈ s, 0 < r {e} ∧ 0 < q {e} := by
  by_contra a
  let u := s.filter (fun e => r {e} = 0)
  have rx : r u = 0 := r.loops _ (fun e he => (Finset.mem_filter.mp he).2)
  have qx : q (s \ u) = 0 := by
    apply q.loops
    intro e he
    obtain ⟨hes,hen⟩ := Finset.mem_sdiff.mp he
    have re : r {e} ≠ 0 := fun ez => hen (Finset.mem_filter.mpr ⟨hes,ez⟩)
    exact Nat.eq_zero_of_not_pos fun qe => a ⟨e,hes,Nat.pos_of_ne_zero re,qe⟩
  have hk := h u (Finset.filter_subset _ _)
  rw [rx,qx] at hk
  omega

lemma AllCuts.restrict (h : AllCuts r q s k) (ht : t ⊆ s)
    (tight : k = r t + q (s \ t)) :
    AllCuts r (q.contract (s \ t)) t (r t) := by
  intro u hu
  have v := h u (hu.trans ht)
  have eq : s \ u = t \ u ∪ s \ t := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    have a : x ∈ u → x ∈ t := fun g => hu g
    have b : x ∈ t → x ∈ s := fun g => ht g
    tauto
  rw [eq] at v
  rw [contract_val]
  omega

lemma AllCuts.reduce (h : AllCuts r q s (k+1))
    (slack : ∀ t ⊆ s, t ≠ ∅ → t ≠ s → k+1 ≠ r t + q (s \ t))
    {e : E} (hr : 0 < r {e}) (hq : 0 < q {e}) :
    AllCuts (r.takeOne e hr) (q.takeOne e hq) s k := by
  intro u hu
  have p := h u hu
  have a := r.le_dec e u
  have b := q.le_dec e (s \ u)
  rw [takeOne_val,takeOne_val]
  by_cases hz : u = ∅
  · subst u
    rw [empty] at p
    omega
  by_cases hs : u = s
  · subst u
    simp only [Finset.sdiff_self,empty] at p
    omega
  have c := slack u hu hz hs
  omega

def combine (t : Finset E) (x y : E → ℕ) (e : E) := if e ∈ t then x e else y e

lemma sum_combine (s t : Finset E) (x y : E → ℕ) :
    (∑ e ∈ s, combine t x y e) = (∑ e ∈ s ∩ t, x e) + ∑ e ∈ s \ t, y e := by
  rw [show (∑ e ∈ s, combine t x y e) =
      (∑ e ∈ s, if e ∈ t then x e else y e) from rfl,Finset.sum_ite]
  rw [show s.filter (fun e => e ∈ t) = s ∩ t by ext; simp,
    show s.filter (fun e => e ∉ t) = s \ t by ext; simp]

lemma combine_feasible {x y : E → ℕ}
    (a : r.Feasible t x) (b : (r.contract t).Feasible (s \ t) y) :
    r.Feasible s (combine t x y) := by
  intro u hu
  have d : u \ t ⊆ s \ t := fun i hi => by
    have p := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hu p.1,p.2⟩
  rw [sum_combine]
  exact (Nat.add_le_add (a _ Finset.inter_subset_right) (b _ d)).trans (r.contract_join _ _)

lemma combine_swap {x y : E → ℕ} (ht : t ⊆ s)
    (a : (q.contract (s \ t)).Feasible t x) (b : q.Feasible (s \ t) y) :
    q.Feasible s (combine t x y) := by
  have f := combine_feasible (s:=s) b (y:=x) (by rw [diff_diff ht]; exact a)
  intro u hu
  apply le_trans _ (f u hu)
  apply Finset.sum_le_sum
  intro e he
  by_cases ht' : e ∈ t <;> simp [combine,ht',hu he]

end ExactStorage.PolyRank
