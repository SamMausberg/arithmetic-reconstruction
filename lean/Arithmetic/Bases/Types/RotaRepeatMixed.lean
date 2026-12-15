import Arithmetic.Bases.Types.RotaRepeatFour

/-!
# Two complementary mixed bases

The same two mixed bases certify the rank inequalities for two nested
families. The more frequent type may be different in the two tests.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Repeat
open Binary

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    {R : Rank α} {A B C D X Y : Finset α} {P Q : ι → Finset α}
    {n m a b c d u v s t l : ℕ}

lemma freq_mono (h : ∀ i, P i ⊆ Q i) (x : α) : freq P x ≤ freq Q x := by
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hx : x ∈ P i
  · simp [hx,h i hx]
  · simp [hx]

lemma Profile.flatten (h : Profile A P 1 l) {S : ι → κ → Finset α}
    (hs : ∀ i, Profile (P i) (S i) t s) :
    Profile A (fun j : ι × κ ↦ S j.1 j.2) t s := by
  refine ⟨fun j ↦ ((hs j.1).sub _).trans (h.sub _),fun _ ↦ (hs _).size _,?_⟩
  intro x hx
  rw [freq,Fintype.sum_prod_type]
  calc
    _ = freq P x * t := by
      rw [freq,sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hm : x ∈ P i
      · rw [if_pos hm,one_mul]; exact (hs i).count _ hm
      · have hn (j : κ) : x ∉ S i j := fun hh ↦ hm ((hs i).sub _ hh)
        simp only [hn,if_false,sum_const_zero,if_neg hm,zero_mul]
    _ = t := by rw [h.count _ hx,one_mul]

private lemma mix_left (hr : Bound R n) (ha : Basis R n A)
    {U V : Bool → Finset α} {S T : Bool → ι → Finset α}
    (hu : Profile A U 1 l) (hfull : ∀ i, R (U i ∪ V i) = n)
    (hs : ∀ i, Profile (U i) (S i) a s)
    (ht : ∀ i, Profile (V i) (T i) b t) (hab : b ≤ a) :
    Covers R n (fun j : Bool × ι ↦ S j.1 j.2 ∪ T j.1 j.2) (a+b) := by
  intro F
  let Z (i : Bool) (j : ι) := S i j ∪ T i j
  let q := n - R F
  have hi (i : Bool) :
      b*q + (a-b) * (R.contract F) (U i) ≤ ∑ j, (R.contract F) (Z i j) := by
    rw [show q = (R.contract F) (U i ∪ V i) from (rank_project (hfull i) hr F).symm]
    have hA (x : α) (hx : x ∈ U i) : a ≤ freq (Z i) x := by
      rw [← (hs i).count x hx]
      exact freq_mono (fun _ ↦ subset_union_left) _
    refine rank_cover_extra _ subset_union_left ?_ ?_
    · intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact hab.trans (hA x hx)
      · rw [← (ht i).count x hx]
        exact freq_mono (fun _ ↦ subset_union_right) _
    · intro x hx
      rw [Nat.add_sub_of_le hab]
      exact hA x hx
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (sum_le_sum fun i _ ↦ hi i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_bool,smul_eq_mul,← mul_sum]
  have hq : q ≤ ∑ i, (R.contract F) (U i) := by simpa [q] using hu.covers hr ha F
  have hw : (a+b)*q = 2*(b*q) + (a-b)*q := by
    rw [← mul_assoc,← add_mul]; congr 1; omega
  exact hw.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _)

lemma mixed_cover (hr : Bound R n) (ha : Basis R n A) (hb : Basis R n B)
    {U V : Bool → Finset α} {S T : Bool → ι → Finset α}
    (hu : Profile A U 1 l) (hv : Profile B V 1 l)
    (hfull : ∀ i, R (U i ∪ V i) = n)
    (hs : ∀ i, Profile (U i) (S i) a s)
    (ht : ∀ i, Profile (V i) (T i) b t) :
    Covers R n (fun j : Bool × ι ↦ S j.1 j.2 ∪ T j.1 j.2) (a+b) := by
  rcases le_total b a with h|h
  · exact mix_left hr ha hu hfull hs ht h
  · have h' (i : Bool) : R (V i ∪ U i) = n := by rw [union_comm,hfull]
    have hc := mix_left hr hb hv h' ht hs h
    simpa only [union_comm (T _ _),add_comm b a] using hc

private lemma nested_family {U : Bool → Finset α} (h : Profile A U 1 (2*m))
    (_ha : u ≤ a) (ha' : a ≤ 2*u) (hu : u ≤ m) :
    ∃ S T : Bool → Fin m → Finset α, (∀ i, Profile (U i) (S i) u (2*u)) ∧
      (∀ i, Profile (U i) (T i) (a-u) (2*(a-u))) ∧ ∀ i j, T i j ⊆ S i j := by
  choose S hs using fun i ↦ regular_profile (Fin m) (s := 2) (u := u)
    (show (U i).card = 2*Fintype.card (Fin m) by rw [h.size,Fintype.card_fin])
    (by simpa using hu)
  choose T ht ht' using fun i ↦ (hs i).extract (show a-u ≤ u by omega)
  exact ⟨S,T,hs,ht,ht'⟩

/-- The same arithmetic suffices when the first two basis placements
are chosen before seeing either of the last two. -/
theorem four_mixed (hm : 0 < m) (hs : a+b+c+d=2*(2*m))
    (ha : u ≤ a) (ha' : a ≤ 2*u) (hu : u ≤ m)
    (hb : v ≤ b) (hb' : b ≤ 2*v) (hv : v ≤ m)
    (hc : u+v+c=2*m)
    (hr : Bound R (2*(2*m))) (hA : Basis R (2*(2*m)) A)
    (hB : Basis R (2*(2*m)) B) (hC : Basis R (2*(2*m)) C) (hD : Basis R (2*(2*m)) D) :
    Four R (2*(2*m)) A B C D a b c d := by
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨U,V,hU,hV,hfull⟩ := half_mix (n := 2*m) hr hA hB
  obtain ⟨S,I,hS,hI,hI'⟩ := nested_family hU ha ha' hu
  obtain ⟨T,J,hT,hJ,hJ'⟩ := nested_family hV hb hb' hv
  have hx := hU.flatten hS
  have hy := hV.flatten hT
  have hx' := hU.flatten hI
  have hy' := hV.flatten hJ
  have hcv := mixed_cover hr hA hB hU hV hfull hS hT
  have hci := mixed_cover hr hA hB hU hV hfull hI hJ
  have hi : Fintype.card (Bool × Fin m) = 2*m := by simp
  obtain ⟨Z,hz,hz'⟩ := complete (t := c) (l := 2*c) hr hC hcv
    (by omega) (by rw [hi];ring) (by omega)
    (fun i ↦ (card_union_le _ _).trans (by rw [hx.size,hy.size];omega))
  rw [show a-u+(b-v) = 2*m-d by omega] at hci
  exact four_pairs hi hs (by omega) hr hD hx hy hz hx' hy'
    (fun _ ↦ hI' _ _) (fun _ ↦ hJ' _ _) (by omega) (by omega) hz' hci

end Rota.Repeat
