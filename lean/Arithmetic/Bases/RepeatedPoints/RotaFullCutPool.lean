import Arithmetic.Bases.RepeatedPoints.RotaFullCutTail
import Arithmetic.Bases.RepeatedPoints.RotaFullDraw

/-! Restricting the flat conditions to the points required in a block.
The bounds supply both the width for counting cuts and the loss needed
to survive independent flag sampling. -/

noncomputable section
open scoped Classical
open Set Rota.Girth
namespace Rota.Full.Pick

variable {β ι : Type*} [Fintype β] [Fintype ι]
    {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

lemma high_cut_bounds (_P : Params n d L h k m) {b r z : ℕ}
    (hb : k*b ≤ 2*n) (hz : (5*10^11)*n*r ≤ z) :
    (n/k^8)*r ≤ z ∧ 4*k*(10^8*b*min (10*d) r) ≤ z := by
  constructor
  · exact (Nat.mul_le_mul_right r ((Nat.div_le_self _ _).trans
      (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 5*10^11)))).trans hz
  · calc
      _ ≤ 4*k*(10^8*b*r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_right ..))
      _ = 4*10^8*(k*b)*r := by ring
      _ ≤ 4*10^8*(2*n)*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
      _ ≤ (5*10^11)*n*r := by nlinarith only [Nat.zero_le (n*r)]
      _ ≤ _ := hz

lemma low_cut_bounds (P : Params n d L h k m) {b r z : ℕ}
    (hb : k*b ≤ 2*n) (hr : r ≤ n) (hz : n^2 ≤ k^7*z) :
    (n/k^8)*r ≤ z ∧ 4*k*(10^8*b*min (10*d) r) ≤ z := by
  have hk := P.kpos
  have h₁ : k^7*(n/k^8) ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by decide : 7 ≤ 8))).trans
      (Nat.mul_div_le _ _)
  have h₂ : k^7*(8*10^9*d) ≤ n := by
    calc
      _ = 8*10^9*k^7*d := by ring
      _ ≤ k*k^7*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (by have := P.Lbig.trans P.Lk; omega))
      _ = k^8*d := by ring
      _ ≤ k^100*d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by decide))
      _ ≤ _ := P.large
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < k^7 by positivity)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul h₁ hr).trans (by rw [← sq]; exact hz)
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < k^7 by positivity)
    calc
      _ ≤ k^7*(4*k*(10^8*b*(10*d))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (min_le_left ..)))
      _ = (k^7*(4*10^9*d))*(k*b) := by ring
      _ ≤ (k^7*(4*10^9*d))*(2*n) := Nat.mul_le_mul_left _ hb
      _ = (k^7*(8*10^9*d))*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ h₂
      _ = n^2 := (sq _).symm
      _ ≤ _ := hz

variable (X : Config M B n d L h k m) (Y : Template X)

def required (s : Block L h) : Set β := {p | p ∉ X.W ∧ Y.q p s = X.size s}

def sources (s : Block L h) : ι → Set β :=
  pool B n L X.A X.F X.W X.D s.1.1

def exterior (s : Block L h) (G : Set β) : Set (ι × β) :=
  labels fun i ↦ sources X s i \ G

def drop (s : Block L h) (G : Set β) : ℕ := rk M (X.F s.1.1) - rk M G

lemma source_sub (s : Block L h) (i : ι) : sources X s i ⊆ X.F s.1.1 := by
  unfold sources pool
  split
  · exact fun _ hp ↦ hp.1.2
  · exact empty_subset _

lemma required_sub (s : Block L h) : required X Y s ⊆ X.F s.1.1 := by
  rintro p ⟨hw,hq⟩
  by_cases hh : p ∈ heavy B n k
  · exact X.flats.marked p hh hw _
  · have hu : p ∉ ultra B n L := fun h ↦ hh (X.ultra_heavy h)
    have hf : flexible X Y.S p s := ⟨⟨hu,hw⟩,by rw [Y.small p hh]; exact mem_univ _⟩
    exact False.elim ((size_pos X s).ne' (hq.symm.trans (Y.reserve p s hf)))

lemma gap_sub (s : Block L h) :
    fixedUltra B n L X.W X.gap s.1 ⊆ required X Y s := by
  intro p hp
  exact ⟨hp.1.2,Y.ultra_full p hp.1.2 hp.1.1 s hp.2⟩

lemma exterior_info {s : Block L h} {G : Set β} (hv : required X Y s ⊆ G)
    {x : ι × β} (hx : x ∈ exterior X s G) :
    x.1 ∈ X.A s.1.1 ∧ x.2 ∈ X.eligible x.1 ∧ slot s ∈ Y.S x.2 ∧ x.2 ∉ G := by
  obtain ⟨hp,hg⟩ := hx
  change x.2 ∈ sources X s x.1 at hp
  have hi : x.1 ∈ X.A s.1.1 := by
    by_contra h
    simp [sources,pool,h] at hp
  rw [sources,X.pools _ _ hi] at hp
  have hm := (X.eligible_info hp).2.1
  refine ⟨hi,hp,?_,hg⟩
  by_contra h
  exact hg (hv ⟨hm.2,Y.mandatory x.2 hm.2 hm.1 s h⟩)

lemma drop_le (s : Block L h) (G : Set β) : drop X s G ≤ n := by
  apply (Nat.sub_le _ _).trans
  have h := M.eRk_le_eRank (X.F s.1.1)
  rw [X.rank] at h
  simpa [rk] using ENat.toNat_le_toNat h (by simp)

lemma cut_bounds (s : Block L h) (G : Set β) (hg : Closed M G) (hf : G ⊆ X.F s.1.1)
    (hv : required X Y s ⊆ G) :
    (n/k^8)*drop X s G ≤ loss (sources X s) G ∧
    4*k*(10^8*X.size s*min (10*d) (drop X s G)) ≤ loss (sources X s) G := by
  have hu := (gap_sub X Y s).trans hv
  rcases le_or_gt (n-d) (rk M G) with hh | hl
  · exact high_cut_bounds X.par (size_upper X s) (X.flats.spread s.1 G hg hf hu hh)
  · exact low_cut_bounds X.par (size_upper X s) (drop_le X s G)
      (X.flats.spread_low s.1 G hg hf hu hl)

def bucket (s : Block L h) (z : ℕ) : Set (Set β) :=
  {G | Closed M G ∧ G ⊆ X.F s.1.1 ∧ required X Y s ⊆ G ∧ loss (sources X s) G = z}

lemma bucket_card (cut : CutAssertion β ι) (s : Block L h) (z : ℕ) (hz : n/k^8 ≤ z) :
    Fintype.card (bucket X Y s z) ≤ n^(20*(z/(n/k^8))) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hw := cut_width X.par
  have hb := cut M (sources X s) (X.F s.1.1) (required X Y s) n (n/k^8) z X.ground
    X.input.rows X.input.cols (by have := X.par.nbig; omega) hw.1 hw.2.1 hz
    (X.flats.flat _) (required_sub X Y s) (source_sub X s)
    (fun G hg hf hv ↦ (cut_bounds X Y s G hg hf hv).1)
  refine le_trans (ncard_le_ncard ?_) hb
  exact fun _ h ↦ ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.le⟩

lemma exterior_card (s : Block L h) (G : Set β) :
    (exterior X s G).ncard = loss (sources X s) G := labels_loss _ _

lemma exterior_lt (s : Block L h) (G : Set β) : loss (sources X s) G < n^4 := by
  rw [← exterior_card]
  apply lt_of_le_of_lt (ncard_bound _)
  rw [Fintype.card_prod, X.input.rows]
  calc
    _ ≤ n*n^2 := Nat.mul_le_mul_left _ X.input.cols
    _ = n^3 := by ring
    _ < n^4 := by
      rw [pow_succ _ 3]
      exact lt_mul_of_one_lt_right (by have := X.par.npos; positivity) (by have := X.par.nbig; omega)

end Rota.Full.Pick
