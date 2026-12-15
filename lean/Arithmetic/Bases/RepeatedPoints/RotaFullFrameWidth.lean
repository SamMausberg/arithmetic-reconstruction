import Arithmetic.Bases.RepeatedPoints.RotaFullFramePaint
import Arithmetic.Bases.Exchanges.RotaTreeHiggs
import Arithmetic.Bases.Packing.RotaWidth

/-!
# Simultaneous placement of prescribed entries

Each prescribed independent row spans after adjoining F. Augment it
by elements of F to a common size, apply the width theorem to the
Higgs lift, then discard the added elements. Coverage survives because
all discarded elements belong to F.
-/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Freeze.Board
open Rota.Girth

variable {β ι : Type*} [Fintype β] [Fintype ι] (D : Board β ι)

def points (g : ι → β → Fin D.b) (c : Fin D.b) : Set β :=
  {x | ∃ i, x ∈ D.Q i ∧ g i x = c}

structure Plan (g : ι → β → Fin D.b) : Prop where
  row : ∀ i, InjOn (g i) (D.Q i)
  unique : ∀ i k, ∀ x ∈ D.Q i, x ∈ D.Q k → g i x = g k x → i = k
  few : ∀ c, (D.points g c).ncard ≤ D.r
  cover : ∀ c, D.M.closure (D.F ∪ D.points g c) = univ

lemma augment (i : D.J) :
    ∃ B, D.Q i ⊆ B ∧ B ⊆ D.F ∪ D.Q i ∧ LiftBase D.M D.F D.r B := by
  have hi : D.M.Indep (D.Q i) := (Q_in i.property).symm ▸ D.ok.indep _ i.property
  have hc : D.M.closure (D.F ∪ D.Q i) = univ := by
    rw [Q_in i.property,D.ok.cover _ i.property]
  obtain ⟨U,hU,hx⟩ := hi.subset_isBasis_of_subset (subset_union_right (s := D.F))
    (by rw [D.ok.ground]; exact subset_univ _)
  have he : U.ncard = D.n := by
    rw [Set.ncard,hU.encard_eq_eRk,← D.M.eRk_closure_eq,hc,← D.ok.ground,
      D.M.eRk_ground,D.ok.rank,ENat.toNat_coe]
  have hh : D.r ≤ U.ncard := by
    have h₁ := D.scale.buffer_width
    have h₂ := D.ok.width
    unfold r
    omega
  obtain ⟨B,hB,hBU,hr⟩ := exists_subsuperset_card_eq hx (D.Q_bound _) hh
  refine ⟨B,hB,hBU.trans hU.subset,hU.indep.subset hBU,hr,?_⟩
  apply le_antisymm (rk_mono _ (subset_univ _))
  rw [← hc,rk_closure]
  exact rk_mono _ (union_subset_union_right _ hB)

lemma width_plan (B : D.J → Set β) (hb : ∀ i, LiftBase D.M D.F D.r (B i)) :
    ∃ f : Labels B → Fin D.b, (∀ c, InjOn Sigma.fst (fiber f c)) ∧
      (∀ c, InjOn Rota.point (fiber f c)) ∧
      ∀ c, LiftBase D.M D.F D.r (Rota.point '' fiber f c) := by
  have he : Fintype.card D.J = D.b := by
    rw [← toFinset_card,← ncard_eq_toFinset_card',D.ok.group]
  let e : D.J ≃ Fin D.b := Fintype.equivFinOfCardEq he
  let i := e.symm ⟨0,D.ok.pos⟩
  obtain ⟨N,hr,hN⟩ := (hb i).exists_matroid D.ok.ground
  have hh (k) : N.IsBase (B k) := (hN _).mpr (hb k)
  have hw : 4*D.r ≤ Fintype.card D.J + 3 :=
    D.scale.buffer_width.trans (by rw [he]; omega)
  obtain ⟨w,h₁,h₂,h₃⟩ := Rota.width N B hh D.r hr hw
  have hf (c) : fiber (e ∘ w) c = fiber w (e.symm c) := by
    ext x
    exact e.apply_eq_iff_eq_symm_apply
  exact ⟨e ∘ w,fun c ↦ by rw [hf]; exact h₁ _,fun c ↦ by rw [hf]; exact h₂ _,
    fun c ↦ by rw [hf]; exact (hN _).mp (h₃ _)⟩

lemma extend_width (B : D.J → Set β) (f : Labels B → Fin D.b) :
    ∃ g : ι → β → Fin D.b, ∀ i : D.J, ∀ x : B i, g i x = f ⟨i,x⟩ := by
  let d : Fin D.b := ⟨0,D.ok.pos⟩
  let g (i : ι) (x : β) :=
    if hi : i ∈ D.J then
      if hx : x ∈ B ⟨i,hi⟩ then f ⟨⟨i,hi⟩,x,hx⟩ else d
    else d
  refine ⟨g,?_⟩
  rintro ⟨i,hi⟩ ⟨x,hx⟩
  simp only [g,dif_pos hi,dif_pos hx]

lemma full_of_rk {X : Set β} (hx : rk D.M X = rk D.M univ) :
    D.M.closure X = univ := by
  apply Subset.antisymm (subset_univ _)
  by_contra hn
  have h := rk_strict_of_closed D.ok.ground (closed_closure D.M X)
    (ssubset_iff_subset_not_subset.mpr ⟨subset_univ _,hn⟩)
  rw [rk_closure,hx] at h
  exact lt_irrefl _ h

theorem plan : ∃ g, D.Plan g := by
  choose B hp hs hb using D.augment
  obtain ⟨f,hrow,hcol,hbase⟩ := D.width_plan B hb
  obtain ⟨g,hg⟩ := D.extend_width B f
  have hu (i : D.J) (x) (hx : x ∈ D.Q i) :
      g i x = f ⟨i,x,hp i hx⟩ := hg i ⟨x,hp i hx⟩
  have hsub (c) : D.points g c ⊆ Rota.point '' fiber f c := by
    rintro x ⟨i,hi,he⟩
    let k : D.J := ⟨i,(mem_Q hi).1⟩
    exact ⟨⟨k,x,hp k hi⟩,(hu k x hi).symm.trans he,rfl⟩
  refine ⟨g,?_,?_,?_,?_⟩
  · intro i x hx y hy he
    let k : D.J := ⟨i,(mem_Q hx).1⟩
    let p : Labels B := ⟨k,x,hp k hx⟩
    let q : Labels B := ⟨k,y,hp k hy⟩
    have h := hrow (g i x) (x₁ := p) (x₂ := q) (hu k x hx).symm
      ((hu k y hy).symm.trans he.symm) rfl
    exact congrArg Rota.point h
  · intro i j x hi hj he
    let k : D.J := ⟨i,(mem_Q hi).1⟩
    let l : D.J := ⟨j,(mem_Q hj).1⟩
    let p : Labels B := ⟨k,x,hp k hi⟩
    let q : Labels B := ⟨l,x,hp l hj⟩
    have h := hcol (g i x) (x₁ := p) (x₂ := q) (hu k x hi).symm
      ((hu l x hj).symm.trans he.symm) rfl
    exact congrArg (fun z ↦ z.1.1) h
  · intro c
    exact (ncard_le_ncard (hsub c)).trans_eq (hbase c).2.1
  intro c
  have hh : Rota.point '' fiber f c ⊆ D.F ∪ D.points g c := by
    rintro _ ⟨⟨i,x⟩,he,rfl⟩
    rcases hs i x.property with hf | hx
    · exact Or.inl hf
    exact Or.inr ⟨i,hx,(hg i x).trans he⟩
  apply D.full_of_rk
  apply le_antisymm (rk_mono _ (subset_univ _))
  rw [← (hbase c).2.2]
  exact rk_mono _ (union_subset subset_union_left hh)

end Rota.Full.Freeze.Board
