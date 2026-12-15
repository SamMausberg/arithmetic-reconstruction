import Arithmetic.Bases.Exceptional.RotaSmallComplete

/-!
# Basis rearrangement when the union has only slightly more than n points

The only additional input here is a triangle decomposition theorem in
even order. All multiplicities of physical points across rows are permitted.
-/
noncomputable section
open scoped Classical
namespace Rota
namespace Small

variable {β ι : Type*} {M : Matroid β} {B : ι → Set β} {n : ℕ}

def supportPoint (x : Labels B) : (⋃ i, B i) :=
  ⟨point x,Set.mem_iUnion.mpr ⟨x.1,x.2.2⟩⟩

lemma seats_of_bases (b : Labels B → ι) (hr : M.eRank = n)
    (hi : ∀ j, Set.InjOn point (fiber b j)) (hb : ∀ j, M.IsBase (point '' fiber b j)) :
    Seats supportPoint b n := by
  constructor
  · intro j
    have hu := (hb j).encard_eq_eRank.trans hr
    rw [(hi j).encard_image] at hu
    rw [Set.ncard,hu,ENat.toNat_coe]
  · intro x y he hp
    exact hi (b y) he rfl (congrArg Subtype.val hp)

lemma rank_bound (M : Matroid β) {T : Set β} (hf : T.Finite) (h : T.ncard ≤ n) :
    M.eRk T ≤ n := by
  apply (M.eRk_le_encard T).trans
  rw [← hf.cast_ncard_eq]
  exact_mod_cast h

end Small
open Small Triangle

theorem small_support_of_triangles (h : EvenAssertion) {β ι : Type*} [Fintype ι]
    (M : Matroid β) (B : ι → Set β) (hB : ∀ i, M.IsBase (B i))
    (n : ℕ) (hι : Fintype.card ι = n) (hr : M.eRank = n)
    (hm : 10^18 * (⋃ i, B i).ncard ≤ (10^18+1)*n) :
    Rearrangement M B := by
  have hf (i : ι) : (B i).Finite :=
    Set.finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans hr)
  letI : ∀ i, Fintype (B i) := fun i ↦ (hf i).fintype
  let X := ⋃ i, B i
  letI : Fintype X := (Set.finite_iUnion hf).fintype
  let p : Labels B → X := supportPoint
  let T := rare n (n/10^9) p
  let U := (Subtype.val : X → β) '' T
  have hc : Seats p Sigma.fst n := seats_of_bases Sigma.fst hr (point_inj_row B)
    (fun i ↦ by rw [row_image]; exact hB i)
  have hm' : 10^18*Fintype.card X ≤ (10^18+1)*n := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact hm
  have ht : T.ncard ≤ n/10^9 := small_rare hc hι hm'
  have hu : M.eRk U ≤ ↑(n/10^9 : ℕ) := by
    exact rank_bound M ((Set.toFinite T).image _) (le_trans Set.ncard_image_le ht)
  have hfin : M.eRank ≠ ⊤ := by rw [hr]; simp
  obtain ⟨b,hb,hi,hbase⟩ := partial_rearrangement M B hB hfin U (n/10^9) hu (by omega)
  have hs : Seats p b n := seats_of_bases b hr hi hbase
  have ht' (x : Labels B) (hx : p x ∈ T) : point x ∈ U := ⟨p x,hx,rfl⟩
  have he : Seated T p Sigma.fst b := fun x hx y hy hxy hby ↦
    hb (b y) ⟨hby,ht' x hx⟩ ⟨rfl,ht' y hy⟩ hxy
  obtain ⟨w,hw,hp,hq⟩ := complete hc hs he (graph_decomp h hc hs he hι hm' ht)
  refine ⟨w,hw,?_,?_⟩
  · intro j x hx y hy heq
    exact hp j hx hy (Subtype.ext heq)
  · intro j
    have hz := congrArg (fun S : Set X ↦ (Subtype.val : X → β) '' S) (hq j)
    simp only [Set.image_image] at hz
    change point '' fiber w j = point '' fiber b j at hz
    rw [hz]
    exact hbase j

end Rota
