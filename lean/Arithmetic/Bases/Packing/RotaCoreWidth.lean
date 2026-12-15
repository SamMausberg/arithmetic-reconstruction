import Arithmetic.Bases.Packing.RotaCoreShrink
import Arithmetic.Bases.Packing.RotaWidth

/-! A rainbow arrangement of the reserved quotient bases.
Only the exceptional rows are retained in the prefix. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular
variable {α β ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {p : α → β} {c b : α → ι} {E I A L : Set ι}
    {R F X : Set α} {U : Set β} {n d t : ℕ}

structure Routed (M : Matroid α) (p : α → β) (c : α → ι) (L : Set ι)
    (F R : Set α) (b : α → ι) : Prop where
  piece : Piece p c L (R ∩ cohort c L) b
  inside : ∀ x ∈ R ∩ cohort c L, b x ∈ L
  base : ∀ j ∈ L, (M.contract F).IsBase (part (R ∩ cohort c L) b j)

lemma Reserve.route (h : Input M c n) (g : Geometry M p n d) (r : Reserve M c F R)
    (hw : 4*(n-rk M F) ≤ L.ncard + 3) :
    ∃ b, Routed M p c L F R b := by
  let B (i : L) := part R c i.val
  have hb (i : L) : (M.contract F).IsBase (B i) := r i
  have hw' : 4*(n-rk M F) ≤ Fintype.card L + 3 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact hw
  obtain ⟨w,hs,_,hu⟩ := width (M.contract F) B hb (n-rk M F)
    (Seed.quotient_rank h.ground h.rk F) hw'
  let D := R ∩ cohort c L
  let pack (x : α) (hx : x ∈ D) : Labels B := ⟨⟨c x,hx.2⟩,x,hx.1,rfl⟩
  let b (x : α) := if hx : x ∈ D then (w (pack x hx)).val else c x
  have he (x : α) (hx : x ∈ D) : b x = (w (pack x hx)).val := dif_pos hx
  have hi (x : α) (hx : x ∈ D) : b x ∈ L := (he x hx).symm ▸ (w (pack x hx)).property
  have hpack (z : Labels B) : point z ∈ D :=
    ⟨z.2.property.1,show c (point z) ∈ L from z.2.property.2.symm ▸ z.1.property⟩
  have hid (z : Labels B) : pack (point z) (hpack z) = z := by
    rcases z with ⟨⟨i,hi⟩,x,hx,he⟩
    change c x = i at he
    subst i
    rfl
  have hbase (j : ι) (hj : j ∈ L) : (M.contract F).IsBase (part D b j) := by
    have eq : part D b j = point '' fiber w ⟨j,hj⟩ := by
      ext x
      constructor
      · intro hx
        exact ⟨pack x hx.1,Subtype.ext ((he x hx.1).symm.trans hx.2),rfl⟩
      · rintro ⟨z,hz,rfl⟩
        refine ⟨hpack z,?_⟩
        rw [he _ (hpack z),hid,show w z = ⟨j,hj⟩ from hz]
    rw [eq]
    exact hu _
  refine ⟨b,⟨inter_subset_right,?_⟩,hi,hbase⟩
  intro x hx y hy heq hr
  rcases hr with hc|hp
  · have hxy : w (pack x hx) = w (pack y hy) :=
      Subtype.ext ((he x hx).symm.trans (heq.trans (he y hy)))
    have he' := hs (w (pack y hy)) (show pack x hx ∈ fiber w _ from hxy)
      (show pack y hy ∈ fiber w _ from rfl) (Subtype.ext hc)
    exact congrArg point he'
  · exact g.inj (hbase (b y) (hi y hy)).indep.of_contract ⟨hx,heq⟩ ⟨hy,rfl⟩ hp

omit [Fintype α] [Fintype ι] in
lemma Routed.restrict (z : Routed M p c L F R b) (he : E ⊆ L) :
    Piece p c E (R ∩ cohort c E) b := by
  have hsub : R ∩ cohort c E ⊆ R ∩ cohort c L := fun _ hx ↦ ⟨hx.1,he hx.2⟩
  exact ⟨inter_subset_right,(z.piece.matches hsub).unique⟩

lemma Routed.fill (h : Input M c n) (z : Routed M p c (E ∪ I) F R b)
    (hx : F ⊆ X) (j : ι) (hj : j ∈ E ∪ I) :
    n-rk M X ≤ gain M (R ∩ cohort c E) b X j + (part (cohort c I \ X) b j).ncard := by
  let P := part (R ∩ cohort c E) b j
  let Q := part (cohort c I \ X) b j
  let Y := part (R ∩ cohort c (E ∪ I)) b j ∪ F
  have hsp : M.Spanning Y :=
    ((Matroid.contract_spanning_iff (show F ⊆ M.E by simp [h.ground])).mp
      (z.base j hj).spanning).1
  have hy : rk M Y = n := by rw [rk,hsp.eRk_eq,h.rank,ENat.toNat_coe]
  have hs : Y ⊆ (P ∪ X) ∪ Q := by
    rintro x (hy|hy)
    · rcases hy.1.2 with he|hi
      · exact .inl (.inl ⟨⟨hy.1.1,he⟩,hy.2⟩)
      by_cases h : x ∈ X
      · exact .inl (.inr h)
      exact .inr ⟨⟨hi,h⟩,hy.2⟩
    · exact .inl (.inr (hx hy))
  have hu := (rk_mono M hs).trans (rk_union_cap M _ _)
  change _ ≤ rk M (P ∪ X) - rk M X + Q.ncard
  omega

private lemma sum_value {Y V : Set α} (a : ℕ) (L : Set ι)
    (hc : ∀ j ∈ L, a ≤ gain M Y b X j + (part V b j).ncard) :
    L.ncard*a ≤ value M Y b L X + V.ncard := by
  have ht := Finset.sum_le_sum (s := L.toFinset)
    (fun j hj ↦ hc j (Set.mem_toFinset.mp hj))
  rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card' L,
    Finset.sum_add_distrib] at ht
  have hu := ncard_le_ncard (show V ∩ cohort b L ⊆ V from inter_subset_left)
  rw [count_rows] at hu
  exact ht.trans (Nat.add_le_add_left hu _)

lemma Routed.protect (h : Input M c n) (z : Routed M p c (E ∪ I) F R b)
    (hd : Disjoint E I) (hx : F ⊆ X) :
    (I.ncard+E.ncard)*(n-rk M X) ≤
      value M (R ∩ cohort c E) b (E ∪ I) X + (cohort c I \ X).ncard := by
  have hu := sum_value (n-rk M X) (E ∪ I) (z.fill h hx)
  rwa [Set.ncard_union_eq hd,Nat.add_comm E.ncard I.ncard] at hu

end Rota.Concentrated
