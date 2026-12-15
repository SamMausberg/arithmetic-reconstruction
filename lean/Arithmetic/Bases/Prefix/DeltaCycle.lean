import Arithmetic.Bases.Prefix.DeltaSelect
import Mathlib.Data.ZMod.Basic

/-! Cyclically pairing the labels in one layer. -/
noncomputable section
open Set Function
namespace Rota.Delta
variable {m : ℕ} [NeZero m]

lemma boundary (P : ZMod m → Prop) (h₀ : P 0) (hbad : ¬ ∀ i, P i) :
    ∃ i, P i ∧ ¬ P (i+1) := by
  by_contra! hn
  have h : ∀ n : ℕ, P n := by
    intro n
    induction n with
    | zero => simpa
    | succ n ih => simpa only [Nat.cast_succ] using hn n ih
  exact hbad (fun i ↦ by simpa only [ZMod.natCast_zmod_val] using h i.val)

/-- The natural coordinate along the reverse walk decreases by one at
    every forward edge except the one at the initial vertex. -/
lemma reverse_index {i a : ZMod m} (h : i ≠ a) :
    (a-i).val = (a-(i+1)).val + 1 := by
  have hh := ZMod.natCast_zmod_val (a-i)
  have hl := (a-i).val_lt
  have hz : (a-i).val ≠ 0 := by
    intro he
    rw [he,Nat.cast_zero] at hh
    exact h (sub_eq_zero.mp hh.symm).symm
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
  rw [hk,Nat.cast_succ] at hh
  rw [hk] at hl ⊢
  rw [← sub_sub, ← hh, add_sub_cancel_right,ZMod.val_natCast_of_lt (by omega : k < m)]

namespace Rank
variable {α : Type*} [Finite α] (R : Rank α) {X : Set α} {x : α}

/-- An orientation of the two available labels. -/
def OrderPair (R : Rank α) (X : Set α) (p : α × α) : Prop :=
  X = {p.1,p.2} ∧ R {p.1,p.2} = 2

omit [Finite α] in
lemma order_start (hc : X.ncard = 2) (hr : R X = 2) (hx : x ∈ X) :
    ∃ p : α × α, R.OrderPair X p ∧ p.1 = x := by
  obtain ⟨u,v,huv,rfl⟩ := ncard_eq_two.mp hc
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact ⟨(x,v),⟨rfl,hr⟩,rfl⟩
  · exact ⟨(x,u),⟨pair_comm _ _,by rw [pair_comm] at hr; exact hr⟩,rfl⟩

lemma order_partner (hc : X.ncard = 2) (hr : R X = 2) (hx : x ∈ R.live) :
    ∃ p : α × α, R.OrderPair X p ∧ R {p.1,x} = 2 := by
  obtain ⟨y,hy,hxy⟩ := R.exists_partner hx hr.ge
  obtain ⟨p,hp,hyp⟩ := R.order_start hc hr hy
  exact ⟨p,hp,by rw [hyp,pair_comm]; exact hxy⟩

lemma orient_from {A : ZMod m → Set α} (hc : ∀ i, (A i).ncard = 2)
    (hr : ∀ i, R (A i) = 2) (a : ZMod m) (p : α × α) (hp : R.OrderPair (A a) p)
    (ha : ∀ q : α × α, R.OrderPair (A (a+1)) q → R {p.1,q.2} = 2) :
    ∃ f : ZMod m → α × α, (∀ i, R.OrderPair (A i) (f i)) ∧
      ∀ i, R {(f i).1,(f (i+1)).2} = 2 := by
  let State := fun n : ℕ ↦ {q : α × α // R.OrderPair (A (a-n)) q}
  have start : R.OrderPair (A (a-(0:ℕ))) p := by simpa using hp
  have next : ∀ n, ∀ q : State n, ∃ r : State (n+1), R {r.1.1,q.1.2} = 2 := by
    intro n q
    have hq : q.1.2 ∈ R.live := (R.pair_live q.property.2).2
    obtain ⟨r,hr',he⟩ := R.order_partner (hc (a-((n+1:ℕ) : ZMod m))) (hr _) hq
    exact ⟨⟨r,hr'⟩,he⟩
  choose step hstep using next
  let f : ∀ n, State n := Nat.rec (motive := State) ⟨p,start⟩ step
  let out := fun i : ZMod m ↦ (f (a-i).val).1
  have hvalid : ∀ i, R.OrderPair (A i) (out i) := by
    intro i
    have hh := (f (a-i).val).property
    simpa only [ZMod.natCast_zmod_val,sub_sub_cancel,out] using hh
  refine ⟨out,hvalid,?_⟩
  intro i
  by_cases h : i = a
  · subst i
    have hh : out a = p := by
      unfold out
      rw [sub_self,ZMod.val_zero]
      rfl
    rw [hh]
    exact ha _ (hvalid _)
  · change R {(f (a-i).val).1.1,(f (a-(i+1)).val).1.2} = 2
    rw [reverse_index h]
    exact hstep _ (f _)

/-- A nonparallel transversal on each edge of the cyclically ordered rows,
    with every label used once. -/
theorem orient_cycle {A : ZMod m → Set α} (hc : ∀ i, (A i).ncard = 2)
    (hr : ∀ i, R (A i) = 2) :
    ∃ L D : ZMod m → α, (∀ i, A i = {L i,D i}) ∧
      (∀ i, R {L i,D i} = 2) ∧ ∀ i, R {L i,D (i+1)} = 2 := by
  obtain ⟨x,y,hxy,hxy'⟩ := ncard_eq_two.mp (hc 0)
  let P := fun i ↦ ∃ p : α × α, R.OrderPair (A i) p ∧ R.cl {p.1} = R.cl {x}
  have h₀ : P 0 := ⟨(x,y),⟨hxy',hxy' ▸ hr 0⟩,rfl⟩
  by_cases h : ∀ i, P i
  · choose f hf he using h
    refine ⟨fun i ↦ (f i).1,fun i ↦ (f i).2,fun i ↦ (hf i).1,
      fun i ↦ (hf i).2,?_⟩
    intro i
    have hi := R.pair_live (hf i).2
    have hj := R.pair_live (hf (i+1)).2
    rw [R.pair_cl_iff hi.1 hj.2,he i,← he (i+1)]
    exact (R.pair_cl_iff hj.1 hj.2).mp (hf (i+1)).2
  · obtain ⟨a,⟨p,hp,hpx⟩,hn⟩ := boundary P h₀ h
    have ha : ∀ q : α × α, R.OrderPair (A (a+1)) q → R {p.1,q.2} = 2 := by
      intro q hq
      by_contra hh
      have hc' := R.cl_congr (R.pair_live hp.2).1 (R.pair_live hq.2).2 hh
      have hswap : R.OrderPair (A (a+1)) (q.2,q.1) :=
        ⟨hq.1.trans (pair_comm _ _), by
          show R {q.2,q.1} = 2
          rw [pair_comm]; exact hq.2⟩
      exact hn ⟨_,hswap,hc'.symm.trans hpx⟩
    obtain ⟨f,hf,hcross⟩ := R.orient_from hc hr a p hp ha
    exact ⟨fun i ↦ (f i).1,fun i ↦ (f i).2,fun i ↦ (hf i).1,
      fun i ↦ (hf i).2,hcross⟩

end Rank
end Rota.Delta
