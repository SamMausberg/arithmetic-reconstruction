import Arithmetic.Bases.RepeatedPoints.RotaFullTwo
import Mathlib.Data.Set.Card.Arithmetic
import Arithmetic.Bases.RepeatedPoints.RotaFullLow

/-! The two protected sets only have to change the half of a preliminary gap.
A point receives a new gap opposite the half that needs it. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Pruning.Zone
open Set Girth
variable {β ι : Type*} [Fintype β] [Fintype ι]
  {n d L h k m : ℕ} {Z : Zone β ι n d L h k m} {F : Fin L → Set β}
  {D : ι → Set β} {r : Fin L} {i : ι} {G : Set β}

lemma State.width (s : Z.State F D) (r : Fin L) :
    rk Z.M (F r) - (n-d) ≤ d := by
  have := (rk_mono Z.M (subset_univ (F r))).trans_eq Z.rank
  have := s.high r
  omega

lemma State.pair (s : Z.State F D) (hs : Z.Strong F D) (r : Fin L) :
    ∃ P : Bool → Set β, (∀ i, P i ⊆ Z.U F \ (Z.U F \ Z.exempt r)) ∧
      Disjoint (P false) (P true) ∧ (∀ i, (P i).ncard ≤ d) ∧
      ∀ i G, Closed Z.M G → G ⊆ F r → Z.U F \ Z.exempt r ⊆ G → P i ⊆ G →
        n-d ≤ rk Z.M G → 5*10^11*n * (rk Z.M (F r) - rk Z.M G) ≤ loss (Z.T F D r) G := by
  obtain ⟨P,ha,hb,hc,hd⟩ := two_protections (V:=Z.U F \ Z.exempt r) (b:=n)
    (c:=5*10^11*n) Z.ground (s.flat r) (s.high r) (Z.pool_in F D r)
    (Z.ultra_in F r) diff_subset Z.par.npos (by omega)
    (fun G hg hf hr => by rw [show 2 * (5*10^11*n) = 10^12*n by ring]; exact hs r G hg hf hr)
    (fun G _ _ hv hg => low_price Z.par (s.low hv hg) (s.width r))
  exact ⟨P,ha,hb,fun i => (hc i).trans (s.width r),hd⟩

def adjust (Z : Zone β ι n d L h k m) (P : Fin L → Bool → Set β) (p : β) : Fin L × Bool :=
  let r := (Z.old p).1
  (r, if p ∈ P r false then true else if p ∈ P r true then false else (Z.old p).2)

variable {P : Fin L → Bool → Set β}

lemma keep_other (Z : Zone β ι n d L h k m) (r : Fin L) (a : Bool) :
    Z.U F \ Z.exempt r ⊆ fixedUltra Z.B n L (Z.W F) (Z.adjust P) (r,a) := by
  rintro p ⟨hp,hn⟩
  exact ⟨hp,fun h => hn ⟨hp.1,congrArg Prod.fst h⟩⟩

lemma protect (hp : ∀ i, P r i ⊆ Z.U F \ (Z.U F \ Z.exempt r))
    (hd : Disjoint (P r false) (P r true)) (a : Bool) :
    P r a ⊆ fixedUltra Z.B n L (Z.W F) (Z.adjust P) (r,a) := by
  intro p h
  have hu := (hp a h).1
  have he : p ∈ Z.exempt r := by
    by_contra hh
    exact (hp a h).2 ⟨hu,hh⟩
  refine ⟨hu,?_⟩
  have hr : (Z.old p).1 = r := he.2
  cases a
  · simp [adjust,hr,h]
  · have ht : p ∉ P r false := fun hx => Set.disjoint_left.mp hd hx h
    simp [adjust,hr,h,ht]

lemma changes (Z : Zone β ι n d L h k m) (hc : ∀ r a, (P r a).ncard ≤ d) :
    k^20 * {p | Z.adjust P p ≠ Z.old p}.ncard ≤ n := by
  have hx : {p | Z.adjust P p ≠ Z.old p} ⊆ ⋃ r, P r false ∪ P r true := by
    intro p hp
    apply mem_iUnion.mpr
    refine ⟨(Z.old p).1,?_⟩
    by_contra h
    have ha : p ∉ P (Z.old p).1 false := fun he => h (.inl he)
    have hb : p ∉ P (Z.old p).1 true := fun he => h (.inr he)
    exact hp (by simp [adjust,ha,hb])
  apply change_price Z.par
  apply (ncard_le_ncard hx).trans
  apply (ncard_iUnion_le_of_fintype _).trans
  apply (Finset.sum_le_sum (fun r _ => (ncard_union_le _ _).trans
    (Nat.add_le_add (hc r false) (hc r true)))).trans
  simp

end Rota.Full.Pruning.Zone
