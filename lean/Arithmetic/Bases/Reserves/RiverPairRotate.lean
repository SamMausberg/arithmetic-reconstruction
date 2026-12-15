import Arithmetic.Bases.Reserves.RiverPairGreedy
/-!
# Cyclic orders and counting greedy hits
-/
noncomputable section
namespace Rota.Girth.River.Pair
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
    {n m : ℕ} {u v x y : α} {i j l : ι} {U S Q : Set α} {w : α → ℝ}


omit [Fintype α] in
lemma Data.ordering (h : Data M c n) (hm : m + 2 = n) (hij : i ≠ j) :
    ∃ σ : Fin m → ι, Order i j σ ∧
      ∀ g : ι → ℕ, (∑ a, g (σ a)) + (g i + g j) = ∑ l, g l := by
  have hcard : Fintype.card (other i j) = m := by
    have he : other i j = ({i,j} : Set ι)ᶜ := by ext l; simp [other,not_or]
    have hk := ncard_add_ncard_compl ({i,j} : Set ι)
    rw [ncard_pair hij,Nat.card_eq_fintype_card,h.rows] at hk
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,he]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun a ↦ (e a).val, ⟨fun a b he ↦ e.injective (Subtype.ext he),
    fun a ↦ (e a).property⟩,?_⟩
  intro g
  have hh := Finset.sum_compl_add_sum ({i,j} : Finset ι) g
  rw [Finset.sum_pair hij,Finset.sum_subtype (p:=fun l ↦ l ∈ other i j) _
    (by intro x; simp [other])] at hh
  rw [← hh]
  congr 1
  exact Equiv.sum_comp e (fun x ↦ g x.val)

omit [Fintype α] [Fintype ι] in
lemma Order.rotate [NeZero m] {σ : Fin m → ι} (hs : Order i j σ) (z : Fin m) :
    Order i j (fun a ↦ σ (a+z)) :=
  ⟨hs.1.comp (Equiv.addRight z).injective,fun a ↦ hs.2 (a+z)⟩

omit [Fintype ι] in
lemma Prefix.count {σ : Fin m → ι} (hp : Prefix M c u v w σ Q m)
    (hs : Order i j σ) (t : ℝ) :
    (∑ a : Fin m, if a.val + gap M c (level w t) (σ a) <
      residual M u v (level w t) then 1 else 0 : ℕ) ≤ (Q ∩ level w t).ncard := by
  rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset]
  refine le_trans (Set.ncard_le_ncard_of_injOn σ ?_ hs.1.injOn) (Set.ncard_image_le
    (f:=c) (s:=Q ∩ level w t))
  intro a ha
  obtain ⟨x,hx,he,hxt⟩ := hp.hit a a.isLt t (Finset.mem_filter.mp ha).2
  exact ⟨x,⟨hx,hxt⟩,he⟩

lemma slot_count {T : ℕ} (ht : T ≤ m) (d : ℕ) :
    T ≤ (∑ a : Fin m, if a.val + d < T then 1 else 0 : ℕ) + d := by
  rw [Finset.sum_boole, Nat.cast_id, ← Nat.sub_le_iff_le_add]
  have hd : T - d ≤ m := by omega
  rw [← Fintype.card_fin (T-d),← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (Fin.castLE hd)
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_sub_iff_add_lt.mp a.isLt⟩
  exact (Fin.castLE_injective hd).injOn

lemma rotation_count [NeZero m] {T : ℕ} (ht : T ≤ m) (d : Fin m → ℕ)
    (hits : Fin m → ℕ)
    (hs : ∀ z : Fin m, (∑ a : Fin m, if a.val + d (a+z) < T then 1 else 0 : ℕ) ≤ hits z) :
    m*T ≤ (∑ z, hits z) + ∑ z, d z := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun z _ ↦ slot_count ht (d z))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
  apply le_trans hh
  apply Nat.add_le_add_right
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (s:=Finset.univ) (fun z _ ↦ hs z))
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact (Equiv.sum_comp (Equiv.addLeft a) (fun z ↦ if a.val + d z < T then (1 : ℕ) else 0)).symm

lemma Data.residual_max (h : Data M c n) (hm : m + 2 = n) (u v : α) (U : Set α) :
    residual M u v U ≤ m := by
  have hh := rk_mono M (subset_univ ({u,v} ∪ U))
  rw [h.rank] at hh
  unfold residual
  omega

end Rota.Girth.River.Pair
