import Arithmetic.Bases.RepeatedPoints.RotaFullBlocksSize
/-! A completed template supplies the two rectangular hypotheses in every block. -/

noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X}
  {Z : Action β ι L h} {T : Block L h → ι → Set β}

namespace Completed

variable (H : Special X Y Z) (C : Completed X Y Z T)

include C

lemma sub (s : Block L h) (i : ι) : T s i ⊆ B i :=
  fun p hp ↦ (C.source i p).mpr ⟨s,hp⟩

lemma sub_freq (s : Block L h) (p : β) : freq (T s) p ≤ freq B p :=
  Set.ncard_le_ncard (fun i hi ↦ C.sub s i hi)

lemma light_flex (s : Block L h) {p : β} (hp : flexible X Y.S p s) :
    p ∈ light (T s) (X.size s) := C.sparse p s hp

lemma buffer_eq (s : Block L h) {i : ι} (hi : X.buffer i = s) :
    T s i = placed B Z i s :=
  C.special i s (fun hh ↦ ((X.passive_iff i s).mp hh).1 hi.symm)

lemma active_eq (s : Block L h) {i : ι} (hi : i ∈ X.A s.1.1) :
    T s i = placed B Z i s :=
  C.special i s (fun hh ↦ ((X.passive_iff i s).mp hh).2 hi)

lemma light_passive (s : Block L h) (i : ι) (ha : i ∉ X.A s.1.1) (hb : X.buffer i ≠ s) :
    X.size s ≤ L^20 * (T s i ∩ light (T s) (X.size s)).ncard := by
  have hp := (X.passive_iff i s).mpr ⟨Ne.symm hb,ha⟩
  refine (C.room i s hp).trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_))
  exact fun p h ↦ ⟨h.1,C.light_flex s h.2⟩

omit C in
lemma private_rare {p : β} {i : ι} (hp : p ∈ X.fixed i \ X.W) :
    p ∉ heavy B n k := by
  intro hh
  rcases hp.1 with hd|hw
  · exact hp.2 (X.flats.heavy_reserve i ⟨hd,hh⟩)
  exact hp.2 hw.2

lemma private_bound (s : Block L h) {p : β} {i : ι} (hp : p ∈ X.fixed i \ X.W) :
    (L^20)^2 * freq (T s) p ≤ X.size s := by
  have hn : ¬ n ≤ k^2 * freq B p := private_rare hp
  exact X.power_rare s ((Nat.mul_le_mul_left _ (C.sub_freq s p)).trans (lt_of_not_ge hn).le)

lemma light_private (s : Block L h) {p : β} {i : ι} (hp : p ∈ X.fixed i \ X.W) :
    p ∈ light (T s) (X.size s) := by
  have hv : 10^6 ≤ (L^20)^2 := (le_trans (by decide : 10^6 ≤ 10^8)
    X.power_large).trans (Nat.le_self_pow (by decide) _)
  exact (Nat.mul_le_mul_right _ hv).trans (C.private_bound s hp)

include H

lemma buffer_fixed (s : Block L h) {i : ι} (hi : X.buffer i = s) :
    X.fixed i ⊆ T s i := by
  rw [C.buffer_eq s hi]
  exact fun p h ↦ ⟨X.fixed_sub i h,by rw [H.fixed i p h,hi]⟩

lemma marked {s : Block L h} {i : ι} {p : β} (hp : p ∈ T s i) (hw : p ∈ X.W) :
    X.buffer i = s := by
  have hf : p ∈ X.fixed i := .inr ⟨C.sub s i hp,hw⟩
  by_contra he
  exact Set.disjoint_left.mp (C.disjoint i _ _ he)
    (C.buffer_fixed H (X.buffer i) rfl hf) hp

lemma bounded (s : Block L h) (p : β) : freq (T s) p ≤ X.size s := by
  by_cases hw : p ∈ X.W
  · exact (Set.ncard_le_ncard (show {i | p ∈ T s i} ⊆ {i | X.buffer i = s} from
      fun _ hi ↦ C.marked H hi hw)).trans_eq (X.groups.card s)
  by_cases hf : flexible X Y.S p s
  · have hh := C.sparse p s hf
    omega
  exact (C.fixed p hw s hf).le.trans (Y.bounds p hw s)

lemma active_light (s : Block L h) (i : ι) (hi : i ∈ X.A s.1.1) :
    T s i ⊆ light (T s) (X.size s) := by
  rw [C.active_eq s hi]
  intro p hp
  rcases (H.allowed i p s hp.2).2.2 with hf|⟨hb,_⟩
  · exact C.light_flex s hf
  exact (X.disjoint hi (congrArg (fun t ↦ t.1.1) hb.symm)).elim

lemma buffer_light (s : Block L h) (i : ι) (hi : X.buffer i = s) :
    T s i \ X.W ⊆ light (T s) (X.size s) := by
  rw [C.buffer_eq s hi]
  intro p hp
  rcases (H.allowed i p s hp.1.2).2.2 with hf|⟨_,hd⟩
  · exact C.light_flex s hf
  exact C.light_private s ⟨hd,hp.2⟩

lemma frame (s : Block L h) :
    Frame M (T s) n (X.size s) (L^20) (X.A s.1.1)
      {i | X.buffer i = s} (X.F s.1.1) X.W X.fixed := by
  refine ⟨X.input.rows,X.ground,X.rank,X.flats.flat _,X.power_large,X.power_big s,
    X.size_le_n s,X.size_pos s,X.groups.card s,?_,C.count s,C.bounded H s,
    C.active_light H s,C.light_passive s,C.buffer_light H s,
    fun _ hi ↦ C.buffer_fixed H s hi,?_,?_,fun i _ ↦ X.power_small s i,
    ?_,?_,fun _ _ _ hp ↦ C.private_bound s hp⟩
  · exact Set.disjoint_left.mpr fun i hi hh ↦
      X.disjoint hi (congrArg (fun t : Block L h ↦ t.1.1) (show X.buffer i = s from hh))
  · exact fun i _ ↦ (X.basis i).indep.subset (X.fixed_sub i)
  · intro i hi
    change X.buffer i = s at hi
    subst s
    exact Set.Subset.antisymm (Set.subset_univ _)
      ((X.flats.spans i).symm.subset.trans (M.closure_mono
        (Set.union_subset_union_right _ (show X.D i ⊆ X.fixed i from subset_union_left))))
  · exact fun i _ p hp ↦ .inr ⟨C.sub s i hp.1,hp.2⟩
  exact fun _ hi ↦ Set.disjoint_left.mpr fun _ hp hw ↦ hi (C.marked H hp hw)

omit C H in
lemma full_heavy {p : β} {s : Block L h} (hw : p ∉ X.W) (hq : Y.q p s = X.size s) :
    ¬ flexible X Y.S p s ∧ p ∈ heavy B n k := by
  have hf : ¬ flexible X Y.S p s :=
    fun h ↦ (X.size_pos s).ne' (hq.symm.trans (Y.reserve p s h))
  refine ⟨hf,?_⟩
  by_contra hl
  apply hf
  exact ⟨⟨fun hh ↦ hl (X.ultra_heavy hh),hw⟩,by rw [Y.small p hl]; trivial⟩

lemma spread (s : Block L h) (G : Set β) (hG : Closed M G) (hs : G ⊆ X.F s.1.1)
    (hc : common (T s) (X.size s) ∩ X.F s.1.1 ⊆ G) :
    10^8 * X.size s * min (10*d) (rk M (X.F s.1.1) - rk M G)
      ≤ outside (T s) (X.A s.1.1) G := by
  have he : outside (T s) (X.A s.1.1) G =
      outside (fun i ↦ placed B Z i s) (X.A s.1.1) G := by
    exact Finset.sum_congr rfl fun i hi ↦ by rw [C.active_eq s (mem_toFinset.mp hi)]
  rw [he]
  apply H.spread s G hG hs
  intro p hp
  obtain ⟨hf,hh⟩ := full_heavy hp.1 hp.2
  exact hc ⟨(C.fixed p hp.1 s hf).trans hp.2,X.flats.marked p hh hp.1 _⟩

lemma mobile (s : Block L h) :
    Mobile M (T s) n d (X.size s) (X.A s.1.1) (X.F s.1.1) := by
  refine ⟨X.input.rows,X.ground,X.rank,X.high,X.flats.flat _,X.par.pos,X.active_big _,
    X.active_small s,C.active_light H s,?_,?_⟩
  · intro i hi
    rw [C.active_eq s hi]
    exact H.inside i s hi
  exact fun G hG hs hc ↦ C.spread H s G hG hs (inter_subset_left.trans hc)

lemma plan : Plan X T :=
  ⟨C.source,C.disjoint,fun s ↦ ⟨C.frame H s,C.mobile H s⟩⟩

end Completed
end Rota.Full
