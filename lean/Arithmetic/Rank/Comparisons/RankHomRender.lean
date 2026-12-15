import Arithmetic.Rank.Comparisons.RankHomNames

/-! The binary matrix compiler uses only duplicate elimination and list indexing. -/
namespace RankHom.Render
open RankLinear RankUniversal.Graphs
variable {I J A B : Type} [DecidableEq A] [DecidableEq B]

abbrev Label (A B : Type) := B × A × A

def atPos {D : Type} [DecidableEq D] (l : List D) (d : D) := l.idxOf d

def alphabet (l : List A) := (l ×ˢ l).dedup
def grid (l : List A) (r : List B) := (r ×ˢ (l ×ˢ l)).dedup

def bit (l : List A) (S : Selector A B) (t : ℕ) (p q : Label A B) : Bool :=
  let i := atPos (alphabet l) p.2
  let j := atPos (alphabet l) q.2
  if t = 0 then decide (p.1 = q.1 ∧ i = j+1)
  else if t = 1 then decide (p = q ∧ i ≠ 0)
  else decide (i = 0 ∧ S.pick p.1 q.1 = some q.2)

def print (l : List A) (r : List B) (S : Selector A B) : Support :=
  let g := grid l r
  ((List.range 3 ×ˢ (g ×ˢ g)).filter (fun p => bit l S p.1 p.2.1 p.2.2)).map
    (fun p => (p.1,atPos g p.2.1,atPos g p.2.2))

def code (l : List A) (r : List B) (S T : Selector A B) : Code :=
  ((grid l r).length,print l r S,print l r T)

theorem listed (l : List A) (r : List B) (S : Selector A B) {t : Fin 3}
    {p q : Label A B} (hp : p ∈ grid l r) (hq : q ∈ grid l r) :
    (t.val,atPos (grid l r) p,atPos (grid l r) q) ∈ print l r S ↔ bit l S t.val p q = true := by
  rw [print,List.mem_map]
  constructor
  · rintro ⟨⟨u,a,b⟩,h,he⟩
    obtain ⟨hm,hb⟩ := List.mem_filter.mp h
    obtain ⟨_,hab⟩ := List.mem_product.mp hm
    obtain ⟨ha,hb'⟩ := List.mem_product.mp hab
    obtain ⟨hu,hrest⟩ := Prod.mk.inj he
    have ea : a = p := (List.idxOf_inj ha hp).mp (Prod.mk.inj hrest).1
    have eb : b = q := (List.idxOf_inj hb' hq).mp (Prod.mk.inj hrest).2
    change u = t.val at hu
    subst a b u
    exact hb
  · intro h
    exact ⟨(t.val,p,q),List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨List.mem_range.mpr t.isLt,List.mem_product.mpr ⟨hp,hq⟩⟩,h⟩,rfl⟩

namespace Names
variable {l : List A} {r : List B}
open Three

def labels (a : Names I A l) (b : Names J B r) {m : ℕ} (e : I × I ≃ Ports m) :
    J × Ports m → Label A B := fun p => (b.f p.1,(a.prod a).f (e.symm p.2))

theorem label_list (a : Names I A l) (b : Names J B r) {m : ℕ} (e : I × I ≃ Ports m) :
    Lists (grid l r) (labels a b e) := by
  intro p
  rw [grid,List.mem_dedup,(b.prod (a.prod a)).covers]
  constructor
  · rintro ⟨⟨j,t⟩,rfl⟩
    exact ⟨(j,e t),by simp [labels,prod]⟩
  · rintro ⟨⟨j,t⟩,rfl⟩
    exact ⟨(j,e.symm t),rfl⟩

omit [DecidableEq A] [DecidableEq B] in
theorem label_inj (a : Names I A l) (b : Names J B r) {m : ℕ} (e : I × I ≃ Ports m) :
    Function.Injective (labels a b e) := by
  intro p q h
  exact Prod.ext (b.inj (Prod.mk.inj h).1)
    (e.symm.injective ((a.prod a).inj (Prod.mk.inj h).2))

noncomputable def position (a : Names I A l) (b : Names J B r) {m : ℕ}
    (e : I × I ≃ Ports m) : J × Ports m ≃ Fin (grid l r).length :=
  (a.label_list b e).equiv (a.label_inj b e) (List.nodup_dedup _)

theorem number [Nonempty I] (a : Names I A l) :
    ∃ m, ∃ e : I × I ≃ Ports m, ∀ i, atPos (alphabet l) ((a.prod a).f i) = (e i).val := by
  classical
  let u := (a.prod a).equiv
  have hp : 0 < (alphabet l).length := (Nat.zero_lt_of_lt (u (Classical.arbitrary _)).isLt)
  let m := (alphabet l).length - 1
  have h : (l ×ˢ l).dedup.length = m+1 := (Nat.sub_add_cancel hp).symm
  exact ⟨m,u.trans (finCongr h),fun _ => rfl⟩

end Names
end RankHom.Render
