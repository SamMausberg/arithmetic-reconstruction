import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-!
# Finite augmented chains over the field with two elements

A chain is indexed by all subsets, including the empty face. We use a
single ambient function space, with cardinality specifying the degree.
-/

noncomputable section
namespace Rota.Hall
open scoped Classical
variable {α β γ : Type*}

abbrev K := ZMod 2
abbrev Chain (α : Type*) := Finset α → K

def atom (s : Finset α) : Chain α := fun t => if t = s then 1 else 0

def cone (x : α) (z : Chain α) : Chain α :=
  fun s => if x ∈ s then z (s.erase x) else 0

def link (x : α) (z : Chain α) : Chain α :=
  fun s => if x ∈ s then 0 else z (insert x s)

def bd [Fintype α] (z : Chain α) : Chain α := fun s => ∑ x, link x z s

def act [Fintype α] (F : Finset α → Chain β) (z : Chain α) : Chain β :=
  fun t => ∑ s, z s * F s t

lemma twice (a : K) : a + a = 0 := by
  rw [← two_mul]
  have h : (2 : K) = 0 := by exact_mod_cast ZMod.natCast_self 2
  rw [h,zero_mul]

lemma twice_cancel (a b : K) : a + (a + b) = b := by rw [← add_assoc,twice,zero_add]

@[simp] lemma atom_self (s : Finset α) : atom s s = 1 := if_pos rfl

@[simp] lemma cone_zero (x : α) : cone x 0 = 0 := by ext; simp [cone]

lemma cone_atom (s : Finset α) (x : α) (h : x ∉ s) :
    cone x (atom s) = atom (insert x s) := by
  funext t
  by_cases hx : x ∈ t
  · have he : t.erase x = s ↔ t = insert x s := by
      constructor
      · intro ht; rw [← ht,Finset.insert_erase hx]
      · intro ht; rw [ht,Finset.erase_insert h]
    simp [cone,hx,atom,he]
  · have he : t ≠ insert x s := fun e => hx (e.symm ▸ Finset.mem_insert_self _ _)
    simp [cone,hx,atom,he]

lemma cone_add (x : α) (v w : Chain α) : cone x (v+w) = cone x v + cone x w := by
  ext s; by_cases h : x ∈ s <;> simp [cone,h]

variable [Fintype α]

@[simp] lemma bd_zero : bd (0 : Chain α) = 0 := by ext; simp [bd,link]

lemma bd_add (v w : Chain α) : bd (v+w) = bd v + bd w := by
  funext s
  unfold bd
  rw [Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by by_cases h : x ∈ s <;> simp [link,h])

lemma bd_cone (x : α) (z : Chain α) : bd (cone x z) = z + cone x (bd z) := by
  funext s
  by_cases hx : x ∈ s
  · have e (y : α) (hne : y ≠ x) :
        link y (cone x z) s = link y z (s.erase x) := by
      by_cases hy : y ∈ s
      · simp [link,hy,hne]
      · simp [link,hy,cone,hx,Finset.erase_insert_of_ne hne]
    change (∑ y, link y (cone x z) s) = z s + cone x (bd z) s
    simp only [cone,if_pos hx,bd]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
      ← Finset.sum_erase_add Finset.univ (fun y => link y z (s.erase x)) (Finset.mem_univ x)]
    have he := Finset.sum_congr (s₁ := Finset.univ.erase x) rfl
      (fun y hy => e y (Finset.mem_erase.mp hy).1)
    rw [he]
    have h₁ : link x (cone x z) s = 0 := if_pos hx
    have h₂ : link x z (s.erase x) = z s := by simp [link,Finset.insert_erase hx]
    rw [h₁,h₂,add_zero,add_comm _ (z s),twice_cancel]
  · have he (y : α) (hy : y ≠ x) : link y (cone x z) s = 0 := by
      simp [link,cone,hx,Ne.symm hy]
    change (∑ y, link y (cone x z) s) = z s + cone x (bd z) s
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun y _ h => he y h)]
    simp [link,cone,hx,Finset.erase_insert hx]

lemma link_bd (x : α) (z : Chain α) : link x (bd z) = bd (link x z) := by
  funext s
  by_cases hx : x ∈ s
  · simp [link,bd,hx]
  · rw [show link x (bd z) s = bd z (insert x s) from if_neg hx]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hy : y = x
    · subst y; simp [link]
    · simp [link,hx,hy,Ne.symm hy,Finset.insert_comm]

@[simp] lemma bd_empty : bd (atom (∅ : Finset α)) = 0 := by
  ext; simp [bd,link,atom]

lemma bd_atom_twice (s : Finset α) : bd (bd (atom s)) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [← cone_atom s x hx,bd_cone,bd_add,bd_cone,ih,cone_zero,add_zero]
    ext
    exact twice _

lemma bd_smaller {s t : Finset α} (h : bd (atom s) t ≠ 0) :
    t ⊆ s ∧ t.card + 1 = s.card := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  change link x (atom s) t ≠ 0 at hx
  by_cases hxt : x ∈ t
  · simp [link,hxt] at hx
  · have he : insert x t = s := by
      by_contra he; simp [link,hxt,atom,he] at hx
    subst s
    exact ⟨Finset.subset_insert _ _,(Finset.card_insert_of_notMem hxt).symm⟩

@[simp] lemma act_atom (F : Finset α → Chain β) (s : Finset α) : act F (atom s) = F s := by
  ext; simp [act,atom]

@[simp] lemma act_zero (F : Finset α → Chain β) : act F 0 = 0 := by ext; simp [act]

lemma act_eval {F : Finset α → Chain β} {v : Chain α} {s : Finset β} (h : act F v s ≠ 0) :
    ∃ t, v t ≠ 0 ∧ F t s ≠ 0 := by
  obtain ⟨t,-,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨t,fun e => ht (by rw [e,zero_mul]),fun e => ht (by rw [e,mul_zero])⟩

lemma act_eq_zero {F : Finset α → Chain β} {v : Chain α} {s : Finset β}
    (h : ∀ t, v t ≠ 0 → F t s = 0) : act F v s = 0 := by
  by_contra hn
  obtain ⟨t,ht,hf⟩ := act_eval hn
  exact hf (h t ht)

lemma cone_act (F : Finset α → Chain β) (v : Chain α) (x : β) :
    cone x (act F v) = act (fun s => cone x (F s)) v := by
  ext s; by_cases hx : x ∈ s <;> simp [cone,act,hx]

variable [Fintype β]

lemma bd_act (F : Finset α → Chain β) (v : Chain α) :
    bd (act F v) = act (fun s => bd (F s)) v := by
  funext t
  have e (x : β) : link x (act F v) t = ∑ s, v s * link x (F s) t := by
    by_cases hx : x ∈ t <;> simp [link,hx,act]
  simp only [bd,act,Finset.mul_sum] at *
  conv_lhs => arg 2; ext x; rw [e]
  rw [Finset.sum_comm]

lemma act_comp (F : Finset α → Chain β) (G : Finset β → Chain γ) (v : Chain α) :
    act G (act F v) = act (fun s => act G (F s)) v := by
  funext y
  simp only [act,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]


@[simp] lemma act_id (v : Chain α) : act atom v = v := by
  ext; simp [act,atom]

lemma act_bd (v : Chain α) : act (fun s => bd (atom s)) v = bd v := by
  rw [← bd_act,act_id]

lemma chain_act (F : Finset α → Chain β) (v : Chain α)
    (h : ∀ s, v s ≠ 0 → bd (F s) = act F (bd (atom s))) :
    bd (act F v) = act F (bd v) := by
  rw [bd_act,← act_bd v, act_comp]
  funext y
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases hs : v s = 0
  · simp [hs]
  · exact congrArg (fun w : Chain β => v s * w y) (h s hs)

lemma trace_bd (F : Finset α → Chain α) :
    (∑ s, bd (F s) s) = ∑ s, act F (bd (atom s)) s := by
  conv_lhs => arg 2; ext s; rw [← act_bd]
  simp only [act]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

end Rota.Hall
