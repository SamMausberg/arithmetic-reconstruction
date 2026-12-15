import Arithmetic.Rank.Operators.RankLinearPrime
import Arithmetic.Rank.Machines.RankTapeFinal

/-!
An integer shift cancels out of all characteristic differences.
Thus the normalized prime spectra pass unchanged to the linear maps.
-/
namespace RankLinear
open RankUniversal RankUniversal.Tape Primrec Filter
open RankUniversal.Calendar (FieldAt prime prime_prim)
open scoped Topology
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

def ratio (K : Type*) [Field K] (F : Selector I J) := delta (level K F)

def Table (F : Selector I J) :=
  (∃ q : ℕ → ℕ, Primrec q ∧ ∀ (K : Type) [Field K] (m : ℕ) [CharP K m],
    ratio K F = rat (q m)) ∧
  (∀ (K : Type) [Field K], ratio K F ∈ allLevels (level K F))

def slope (F : Selector I J) (i : ℕ) :=
  (4:ℝ)^(prime i) * (ratio ℚ F - ratio (FieldAt i) F)

def Drops (F : Selector I J) := ∃ n, ∀ i ≥ n, ∀ j ≥ i, slope F j ≤ slope F i

theorem slopes (g : Graphs.GraphInput) : slope (build (Graphs.graph g)) = gap g := by
  funext i
  rw [slope,ratio,ratio,(builds _ _).value,(builds _ _).value,add_sub_add_left_eq_sub]
  rfl

theorem table {g : Graphs.GraphInput} (h : Effective.{0} g)
    (ha : ∀ (K : Type) [Field K], Graphs.Strict.Attained K g) :
    Table (build (Graphs.graph g)) := by
  obtain ⟨q,hq,he⟩ := h
  let b := cost (Fin g.1)
  refine ⟨⟨fun i => Nat.pair (b*bot (q i) + top (q i)) (bot (q i)-1),?_,?_⟩,
    fun K _ => (builds _ _).attainment.mpr (ha K)⟩
  · exact pair_prim.comp (nat_add.comp (nat_mul.comp (const b) (bot_prim.comp hq))
      (top_prim.comp hq)) (nat_sub.comp (bot_prim.comp hq) (const 1))
  · intro K _ m _
    have hp := bot_pos (q m)
    rw [ratio,(builds _ _).value,rat_pair,Nat.cast_sub hp,Nat.cast_one,sub_add_cancel]
    change (b:ℝ) + Graphs.Strict.val K g = _
    rw [he K m,rat_eq,Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_right₀ _ (by positivity)]

theorem Table.exact {F : Selector I J} (h : Table F) :
    ∃ a, Primrec a ∧ ∀ i, rat (a i) = max 0 (slope F i) := by
  obtain ⟨q,hq,he⟩ := h.1
  refine ⟨fun i => scaledDifference (q 0) (q (prime i)) (prime i),
    (scaledDifference_prim _).comp (hq.comp prime_prim) prime_prim,?_⟩
  intro i
  rw [slope,he ℚ 0,he (FieldAt i) (prime i),scaledDifference_eq]

theorem classification {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    LimitReal x ↔ ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (F : Selector I J),
      Table F ∧ Tendsto (slope F) atTop (𝓝 x) := by
  constructor
  · intro h
    obtain ⟨g,hg,ha,hl⟩ := (Tape.classification hx hx').mp h
    exact ⟨_,_,inferInstance,inferInstance,build (Graphs.graph g),table hg ha,
      by rwa [slopes]⟩
  · rintro ⟨I,J,hI,hJ,F,hg,hl⟩
    obtain ⟨q,hq,he⟩ := hg.exact
    have hm := (tendsto_const_nhds (x:=(0:ℝ))).max hl
    rw [max_eq_right hx] at hm
    exact ⟨q,hq.to_comp,hm.congr' (Eventually.of_forall (fun n => (he n).symm))⟩

theorem upper_classification {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    UpperCE x ↔ ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (F : Selector I J),
      Table F ∧ Tendsto (slope F) atTop (𝓝 x) ∧ Drops F := by
  constructor
  · intro h
    obtain ⟨g,⟨hg,ha,hl⟩,hf⟩ := (Tape.upper_classification hx hx').mp h
    exact ⟨_,_,inferInstance,inferInstance,build (Graphs.graph g),table hg ha,
      by rwa [slopes],by rw [Drops,slopes]; exact hf⟩
  · rintro ⟨I,J,hI,hJ,F,hg,hl,⟨n,hn⟩⟩
    obtain ⟨q,hq,he⟩ := hg.exact
    have hm := (tendsto_const_nhds (x:=(0:ℝ))).max hl
    rw [max_eq_right hx] at hm
    have hp : PrimrecPred (fun p : ℕ × ℕ => rat (q (p.2+n)) < rat p.1) :=
      rat_lt.comp (hq.comp (nat_add.comp snd (const n))) fst
    apply (re_exists hp).of_eq
    intro u
    simp only [he]
    constructor
    · rintro ⟨t,ht⟩
      have hb : x ≤ slope F (t+n) :=
        le_of_tendsto hl ((eventually_ge_atTop (t+n)).mono
          (fun i hi => hn (t+n) (by omega) i hi))
      exact (hb.trans (le_max_right _ _)).trans_lt ht
    · intro hu
      obtain ⟨t,ht⟩ := eventually_atTop.1 ((tendsto_order.mp hm).2 _ hu)
      exact ⟨t,ht (t+n) (by omega)⟩

end
end RankLinear
