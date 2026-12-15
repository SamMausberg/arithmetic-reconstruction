import Arithmetic.Rank.Decidability.RankStrictJoin

/-!
Synchronized dilation proves additivity under disjoint union and the
maximum law under graph join, even when neither infimum is attained.
These operations give many-one reductions between order and equality.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 RankGap.Profiles Primrec
noncomputable section

variable (K : Type*) [Field K] (s t : GraphInput)

abbrev val (K : Type*) [Field K] (s : GraphInput) := fractionalHaemers K (graph s)
abbrev cost (K : Type*) [Field K] (s : GraphInput) := least K (graph s)

theorem synchronize {x y : ℝ} (hx : val K s < x) (hy : val K t < y) :
    ∃ n : ℕ, 0 < n ∧ (cost K s n:ℝ)/n < x ∧ (cost K t n:ℝ)/n < y := by
  obtain ⟨m,hm,ha⟩ := near_ratio K s 1 (by simpa [val] using hx)
  obtain ⟨l,hl,hb⟩ := near_ratio K t 1 (by simpa [val] using hy)
  rw [Nat.cast_one,one_mul] at ha hb
  have pp := Nat.mul_pos hm hl
  refine ⟨m*l,pp,?_,?_⟩
  · have hh := Nat.cast_le (α := ℝ) |>.mpr ((subadd K (graph s)).multiple m l)
    rw [Nat.cast_mul] at hh
    rw [div_lt_iff₀ (Nat.cast_pos.mpr pp),Nat.cast_mul,←mul_assoc]
    exact hh.trans_lt (mul_lt_mul_of_pos_right ha (Nat.cast_pos.mpr hl))
  · have hh := Nat.cast_le (α := ℝ) |>.mpr ((subadd K (graph t)).multiple l m)
    rw [Nat.cast_mul] at hh
    rw [div_lt_iff₀ (Nat.cast_pos.mpr pp),mul_comm m l,Nat.cast_mul,←mul_assoc]
    exact hh.trans_lt (mul_lt_mul_of_pos_right hb (Nat.cast_pos.mpr hm))

theorem sum_value : val K (join s t) = val K s + val K t := by
  apply le_antisymm
  · by_contra! hn
    let δ := (val K (join s t) - (val K s+val K t))/2
    have hp : 0 < δ := by unfold δ; linarith
    obtain ⟨n,hn',ha,hb⟩ := synchronize K s t (lt_add_of_pos_right _ hp)
      (lt_add_of_pos_right _ hp)
    have hw := value_le hn' (join_profile (minimum K (graph s) n) (minimum K (graph t) n)).1
    change val K (join s t) ≤ ((cost K s n + cost K t n:ℕ):ℝ)/n at hw
    rw [Nat.cast_add,add_div] at hw
    unfold δ at ha hb
    linarith only [ha,hb,hw]
  · apply (glb K _).2
    rintro _ ⟨n,hn,r,hr,rfl⟩
    have hl := join_profile (minimum K (graph s) n) (minimum K (graph t) n)
    have hh := div_le_div_of_nonneg_right (Nat.cast_le.mpr (hl.2 hr))
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    rw [Nat.cast_add,add_div] at hh
    exact (add_le_add (value_le hn (minimum K (graph s) n).1)
      (value_le hn (minimum K (graph t) n).1)).trans hh

theorem max_value : val K (link s t) = max (val K s) (val K t) := by
  apply le_antisymm
  · by_contra! hn
    obtain ⟨ha,hb⟩ := max_lt_iff.mp hn
    obtain ⟨n,hn',hs,ht⟩ := synchronize K s t ha hb
    have hw := value_le hn' (link_profile (minimum K (graph s) n) (minimum K (graph t) n)).1
    change val K (link s t) ≤ ((max (cost K s n) (cost K t n):ℕ):ℝ)/n at hw
    rcases le_total (cost K s n) (cost K t n) with h|h
    · rw [max_eq_right h] at hw
      exact ht.not_ge hw
    · rw [max_eq_left h] at hw
      exact hs.not_ge hw
  · apply (glb K _).2
    rintro _ ⟨n,hn,r,hr,rfl⟩
    have hl := link_profile (minimum K (graph s) n) (minimum K (graph t) n)
    apply max_le
    · exact (value_le hn (minimum K (graph s) n).1).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr ((le_max_left _ _).trans (hl.2 hr)))
          (Nat.cast_nonneg n))
    · exact (value_le hn (minimum K (graph t) n).1).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr ((le_max_right _ _).trans (hl.2 hr)))
          (Nat.cast_nonneg n))

def Order (p : GraphInput × GraphInput) := val K p.1 ≤ val K p.2
def Equal (p : GraphInput × GraphInput) := val K p.1 = val K p.2

def toEquality (p : GraphInput × GraphInput) := (link p.1 p.2,p.2)
def toOrder (p : GraphInput × GraphInput) :=
  (join (link p.1 p.2) (link p.1 p.2),join p.1 p.2)

theorem toEquality_prim : Primrec toEquality := (link_prim.comp fst snd).pair snd

theorem toOrder_prim : Primrec toOrder :=
  (join_prim.comp (link_prim.comp fst snd) (link_prim.comp fst snd)).pair (join_prim.comp fst snd)

theorem order_to_equality : Order K ≤₀ Equal K := by
  refine ⟨toEquality,toEquality_prim.to_comp,?_⟩
  rintro ⟨s,t⟩
  change val K s ≤ val K t ↔ val K (link s t) = val K t
  rw [max_value,max_eq_right_iff]

theorem equality_to_order : Equal K ≤₀ Order K := by
  refine ⟨toOrder,toOrder_prim.to_comp,?_⟩
  rintro ⟨s,t⟩
  change val K s = val K t ↔ val K (join (link s t) (link s t)) ≤ val K (join s t)
  rw [sum_value,sum_value,max_value]
  rcases le_total (val K s) (val K t) with h|h
  · rw [max_eq_right h]
    constructor <;> intro he <;> linarith
  · rw [max_eq_left h]
    constructor <;> intro he <;> linarith

end
end RankUniversal.Graphs.Strict
