import Arithmetic.Bases.Prefix.DeltaRectangle

/-! The terminal step at rank four. -/
noncomputable section
open Set
namespace Rota.Delta
variable {α : Type*} [Finite α]

lemma cover_four {X P Q : Set α} (hX : X.ncard = 4) (hp : 2 ≤ P.ncard)
    (hq : 2 ≤ Q.ncard) (hpx : P ⊆ X) (hqx : Q ⊆ X) (hd : Disjoint P Q) :
    X = P ∪ Q ∧ P.ncard = 2 ∧ Q.ncard = 2 := by
  have hs := union_subset hpx hqx
  have hl := ncard_mono hs
  have he := ncard_union_eq hd
  exact ⟨(eq_of_subset_of_ncard_le hs (by omega)).symm,by omega,by omega⟩

lemma distinct_choices {S A B : Set α} (hs : S.ncard = 2)
    (ha : ∃ x ∈ S, x ∈ A) (hb : ∃ x ∈ S, x ∈ B) (hab : S ⊆ A ∪ B) :
    ∃ x ∈ S, ∃ y ∈ S, x ∈ A ∧ y ∈ B ∧ x ≠ y := by
  obtain ⟨x,hx,hx'⟩ := ha
  obtain ⟨y,hy,hy'⟩ := hb
  by_cases h : x = y
  · subst y
    obtain ⟨z,hz,hn⟩ : ∃ z ∈ S, z ≠ x := by
      by_contra! hh
      have h₁ := ncard_mono (show S ⊆ {x} from fun a h ↦ hh a h)
      rw [ncard_singleton] at h₁
      omega
    rcases hab hz with h₁ | h₁
    · exact ⟨z,hz,x,hx,h₁,hy',hn⟩
    · exact ⟨x,hx,z,hz,hx',h₁,hn.symm⟩
  · exact ⟨x,hx,y,hy,hx',hy',h⟩

namespace Rank

variable (R : Rank α) {U T V X Y P Q A B : Set α} {x x' y y' : α}

/-- A matching of two two-element sets into independent pairs. -/
def Paired (R : Rank α) (X Y : Set α) : Prop :=
  ∃ x x' y y', X = {x,x'} ∧ Y = {y,y'} ∧ x ≠ x' ∧ y ≠ y' ∧
    R {x,y} = 2 ∧ R {x',y'} = 2

lemma cross_two (hx : R {x,x'} = 2) (hy : R {y,y'} = 2) :
    (R {x,y} = 2 ∧ R {x',y'} = 2) ∨ (R {x,y'} = 2 ∧ R {x',y} = 2) := by
  obtain ⟨lx,lx'⟩ := R.pair_live hx
  obtain ⟨ly,ly'⟩ := R.pair_live hy
  rw [R.pair_cl_iff lx lx'] at hx
  rw [R.pair_cl_iff ly ly'] at hy
  rw [R.pair_cl_iff lx ly,R.pair_cl_iff lx' ly',R.pair_cl_iff lx ly',
      R.pair_cl_iff lx' ly]
  grind

lemma paired_of_bases (hn : R univ = 2) (hx : R.Base X) (hy : R.Base Y) :
    R.Paired X Y := by
  obtain ⟨x,x',hxx',rfl⟩ := ncard_eq_two.mp ((R.base_ncard hx).trans hn)
  obtain ⟨y,y',hyy',rfl⟩ := ncard_eq_two.mp ((R.base_ncard hy).trans hn)
  rcases R.cross_two (hx.1.trans hn) (hy.1.trans hn) with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨x,x',y,y',rfl,rfl,hxx',hyy',ha,hb⟩
  · exact ⟨x,x',y',y,rfl,pair_comm _ _,hxx',hyy'.symm,ha,hb⟩

omit [Finite α] in
lemma paired_of_all (hx : X.ncard = 2) (hy : Y.ncard = 2)
    (h : ∀ x ∈ X, ∀ y ∈ Y, R {x,y} = 2) : R.Paired X Y := by
  obtain ⟨x,x',hxx',rfl⟩ := ncard_eq_two.mp hx
  obtain ⟨y,y',hyy',rfl⟩ := ncard_eq_two.mp hy
  exact ⟨x,x',y,y',rfl,rfl,hxx',hyy',h _ (by simp) _ (by simp),
    h _ (by simp) _ (by simp)⟩

namespace Rect
variable {R : Rank α}

lemma cover (h : R.Rect U T X Y P Q A B) (g : R.Rect U V X Y P Q B A)
    (hn : R univ = 4) :
    X = ((R.res U X).live ∩ P) ∪ ((R.res U X).live ∩ Q) ∧
      ((R.res U X).live ∩ P).ncard = 2 ∧ ((R.res U X).live ∩ Q).ncard = 2 := by
  exact cover_four ((R.base_ncard h.bx).trans hn) (h.min_core g)
    (h.swap.min_core g.swap) (inter_subset_left.trans (R.res_live_subset U X))
    (inter_subset_left.trans (R.res_live_subset U X))
    ((R.res U X).live_disjoint h.fst_point h.swap.fst_point h.pq)

lemma wing_eq (h : R.Rect U T X Y P Q A B) (g : R.Rect U V X Y P Q B A)
    (hn : R univ = 4) : X \ Q = (R.res U X).live ∩ P := by
  obtain ⟨he,-⟩ := h.cover g hn
  have hd := (R.res U X).live_disjoint h.fst_point h.swap.fst_point h.pq
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    rw [he] at hx
    exact hx.elim id (fun hh ↦ (hx' hh.2).elim)
  · rintro ⟨hl,hp⟩
    exact ⟨R.res_live_subset U X hl,
      fun hq ↦ Set.disjoint_left.mp hd ⟨hl,hp⟩ ⟨hl,hq⟩⟩

lemma wing_card (h : R.Rect U T X Y P Q A B) (g : R.Rect U V X Y P Q B A)
    (hn : R univ = 4) : (X \ Q).ncard = 2 := by
  rw [h.wing_eq g hn]
  exact (h.cover g hn).2.1

lemma wings_disjoint (h : R.Rect U T X Y P Q A B) (g : R.Rect U V X Y P Q B A)
    (hn : R univ = 4) : Disjoint (X \ Q) (X \ P) := by
  rw [h.wing_eq g hn,h.swap.wing_eq g.swap hn]
  exact (R.res U X).live_disjoint h.fst_point h.swap.fst_point h.pq

lemma wing_cases (h : R.Rect U T X Y P Q A B) (g : R.Rect U V X Y P Q B A)
    (hn : R univ = 4) (hx : x ∈ X) : x ∈ X \ Q ∨ x ∈ X \ P := by
  rw [h.wing_eq g hn,h.swap.wing_eq g.swap hn]
  rw [(h.cover g hn).1] at hx
  exact hx

lemma distinct_live (h : R.Rect U T X Y P Q A B) (g : R.Rect U V X Y P Q B A)
    (hn : R univ = 4) :
    ∃ x ∈ X \ Q, ∃ x' ∈ X \ Q, x ∈ (R.over T).live ∧ x' ∈ (R.over V).live ∧ x ≠ x' := by
  apply distinct_choices (h.wing_card g hn) h.exists_live g.exists_live
  let D := R.cl T ∩ R.cl V
  have hc := h.wing_card g hn
  have h₁ := (h.fork g).rank_mod_common (S := D) inter_subset_left inter_subset_right
  have h₂ := (R.over D).cap (X \ Q)
  have he : R.over D (X \ Q) = (X \ Q).ncard := by omega
  intro x hx
  have hk : x ∈ (R.over D).live := by
    simpa using (R.over D).subrank he (singleton_subset_iff.mpr hx)
  by_contra hh
  have ht := (R.over T).singleton x
  have hv := (R.over V).singleton x
  have h₃ : ¬ (R.over T {x} = 1 ∨ R.over V {x} = 1) := hh
  have hm : x ∈ D := ⟨(R.mem_cl_iff T x).mpr (by omega), (R.mem_cl_iff V x).mpr (by omega)⟩
  have hh' := (R.mem_cl_iff D x).mp (R.subset_cl D hm)
  change R.over D {x} = 1 at hk
  omega

lemma quotient_cross (h : R.Rect U T X Y P Q A B) (g : R.Rect U V X Y P Q B A)
    (hn : R univ = 4) (hx : x ∈ X \ Q) (hy : y ∈ Y \ A) :
    R.over U {x,y} = 2 := by
  exact (h.fork g).quotient_pair (R.subrank h.bx.2 diff_subset)
    (R.subrank h.byy.2 diff_subset) (h.wing_card g hn)
    (h.swap.flip.wing_card g.flip hn) hx hy

lemma quotient_all (h : R.Rect U T X Y P Q A B) (g : R.Rect U V X Y P Q B A)
    (hn : R univ = 4) (hx : x ∈ X) (hy : y ∈ Y) :
    R.over U {x,y} = 2 := by
  rcases h.wing_cases g hn hx with hx | hx <;>
    rcases h.flip.wing_cases g.swap.flip hn hy with hy | hy
  · exact g.quotient_cross h hn hx hy
  · exact h.quotient_cross g hn hx hy
  · exact h.swap.quotient_cross g.swap hn hx hy
  · exact g.swap.quotient_cross h.swap hn hx hy

lemma terminal (h : R.Rect U T X Y P Q A B) (g : R.Rect U V X Y P Q B A)
    (hn : R univ = 4) :
    R.Select X Y T V (R.over U).Paired := by
  obtain ⟨x,hx,x',hx',ltx,lvx',hne⟩ := h.distinct_live g hn
  obtain ⟨y,hy,hxy⟩ := (R.over T).cross_partner h.fst_rank h.apart hx ltx
  obtain ⟨y',hy',hxy'⟩ := (R.over V).cross_partner g.fst_rank g.apart hx' lvx'
  have hne' : y ≠ y' := by
    rintro rfl
    exact Set.disjoint_left.mp (h.flip.wings_disjoint g.swap.flip hn) hy hy'
  refine ⟨x,hx.1,x',hx'.1,y,hy.1,y',hy'.1,hne,hne',hxy,hxy',?_⟩
  have h₁ := ncard_diff_add_ncard_of_subset (pair_subset_iff.mpr ⟨hx.1,hx'.1⟩)
  have h₂ := ncard_diff_add_ncard_of_subset (pair_subset_iff.mpr ⟨hy.1,hy'.1⟩)
  rw [ncard_pair hne,R.base_ncard h.bx,hn] at h₁
  rw [ncard_pair hne',R.base_ncard h.byy,hn] at h₂
  exact (R.over U).paired_of_all (by omega) (by omega)
    (fun _ hu _ hv ↦ h.quotient_all g hn hu.1 hv.1)

end Rect

/-- At rank four, the two prescribed complements can be filled even when
    the residual dual graphs are the two opposite perfect matchings. -/
theorem four_complements (hn : R univ = 4) (hX : R.Base X) (hY : R.Base Y)
    (hT : R.Comp U T) (hV : R.Comp U V) :
    R.Select X Y T V (R.over U).Paired := by
  by_cases hf : Fits (R.graph U X Y T) (R.graph U X Y V)
  · obtain ⟨x,hx,x',hx',y,hy,y',hy',hne,hne',ht,hv,hbx,hby⟩ :=
      R.preserve_of_fits hX hY hT.low hf
    have hu := R.over_univ U
    rw [hT.low,hn] at hu
    exact ⟨x,hx,x',hx',y,hy,y',hy',hne,hne',ht,hv,
      (R.over U).paired_of_bases (by omega) hbx hby⟩
  obtain ⟨P,Q,A,B,hpq,hab,he,hf'⟩ := crossed
    (hT.graph_rich hX hY) (hV.graph_rich hX hY) hf
  have h : R.Rect U T X Y P Q A B := ⟨hT,hX,hY,hpq,hab,he⟩
  have g : R.Rect U V X Y P Q B A := ⟨hV,hX,hY,hpq,hab.symm,hf'⟩
  exact h.terminal g hn

end Rank
end Rota.Delta
