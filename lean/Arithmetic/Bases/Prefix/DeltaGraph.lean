import Arithmetic.Bases.Prefix.DeltaResidual

/-! Bipartite graphs of active residual classes. -/
noncomputable section
open Set
namespace Rota.Delta

section Graph

variable {β γ : Type*} {G H K : Set (β × γ)}

/-- A disjoint pair of edges, the first in G and the second in H. -/
def Fits (G H : Set (β × γ)) : Prop :=
  ∃ a b c d, (a,c) ∈ G ∧ (b,d) ∈ H ∧ a ≠ b ∧ c ≠ d

lemma fits_self (h₁ : ∃ a b c d, (a,c) ∈ G ∧ (b,d) ∈ G ∧ a ≠ b)
    (h₂ : ∃ a b c d, (a,c) ∈ G ∧ (b,d) ∈ G ∧ c ≠ d) : Fits G G := by
  obtain ⟨a,b,c,d,hac,hbd,hab⟩ := h₁
  by_cases hcd : c = d
  · subst d
    obtain ⟨a',b',c',d',ha',hb',hcd⟩ := h₂
    obtain ⟨x,y,hxy,hy⟩ : ∃ x y, (x,y) ∈ G ∧ c ≠ y := by
      by_cases hh : c = c'
      · exact ⟨b',d',hb',hh ▸ hcd⟩
      · exact ⟨a',c',ha',hh⟩
    by_cases hh : a = x
    · exact ⟨b,x,c,y,hbd,hxy,by grind,hy⟩
    · exact ⟨a,x,c,y,hac,hxy,hh,hy⟩
  · exact ⟨a,b,c,d,hac,hbd,hab,hcd⟩

lemma Fits.symm (h : Fits G H) : Fits H G := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨b,a,d,c,h₂,h₁,h₃.symm,h₄.symm⟩

lemma forced_cross (hh : Fits H H) (hbad : ¬ Fits G H)
    {a b : β} {c d : γ} (hac : (a,c) ∈ G) (hbd : (b,d) ∈ G)
    (hab : a ≠ b) (hcd : c ≠ d) : H = {(a,d),(b,c)} := by
  have hsub : H ⊆ {(a,d),(b,c)} := by
    rintro ⟨x,y⟩ hxy
    have h₁ : a = x ∨ c = y := by
      by_contra! h
      exact hbad ⟨a,x,c,y,hac,hxy,h.1,h.2⟩
    have h₂ : b = x ∨ d = y := by
      by_contra! h
      exact hbad ⟨b,x,d,y,hbd,hxy,h.1,h.2⟩
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    grind
  apply Subset.antisymm hsub
  obtain ⟨a',b',c',d',h₁,h₂,h₃,h₄⟩ := hh
  have ha := hsub h₁
  have hb := hsub h₂
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at ha hb
  rw [pair_subset_iff]
  grind

lemma crossed (hg : Fits G G) (hh : Fits H H) (hbad : ¬ Fits G H) :
    ∃ a b c d, a ≠ b ∧ c ≠ d ∧ G = {(a,c),(b,d)} ∧ H = {(a,d),(b,c)} := by
  obtain ⟨a,b,c,d,hac,hbd,hab,hcd⟩ := hg
  have hf := forced_cross hh hbad hac hbd hab hcd
  have hm := pair_subset_iff.mp hf.ge
  have hback := forced_cross (show Fits G G from ⟨a,b,c,d,hac,hbd,hab,hcd⟩)
    (fun h ↦ hbad h.symm) hm.1 hm.2 hab hcd.symm
  exact ⟨a,b,c,d,hab,hcd,hback,hf⟩

lemma fits_three (hg : Fits G G) (hh : Fits H H) (hk : Fits K K) :
    Fits G H ∨ Fits G K ∨ Fits H K := by
  by_cases h : Fits G H
  · exact Or.inl h
  by_cases h' : Fits G K
  · exact Or.inr (Or.inl h')
  obtain ⟨a,b,c,d,hac,hbd,hab,hcd⟩ := hg
  have h₁ := forced_cross hh h hac hbd hab hcd
  have h₂ := forced_cross hk h' hac hbd hab hcd
  rw [← h₁] at h₂
  exact Or.inr (Or.inr (h₂.symm ▸ hh))

end Graph

namespace Rank

variable {α : Type*} [Finite α] (R : Rank α) {U T V W X Y : Set α} {x y : α}

/-- The two factors of the edge set are parallel classes in the residual duals. -/
def graph (U X Y T : Set α) : Set (Set α × Set α) :=
  {e | ∃ x ∈ (R.res U X).live, ∃ y ∈ (R.res U Y).live,
    R.over T {x,y} = 2 ∧ (R.res U X).cl {x} = e.1 ∧ (R.res U Y).cl {y} = e.2}

lemma graph_swap {a b : Set α} :
    (a,b) ∈ R.graph U X Y T ↔ (b,a) ∈ R.graph U Y X T := by
  constructor <;> rintro ⟨x,hx,y,hy,hxy,h₁,h₂⟩ <;>
    exact ⟨y,hy,x,hx,(pair_comm x y) ▸ hxy,h₂,h₁⟩

namespace Comp

variable {R : Rank α}

lemma graph_left (h : R.Comp U T) (hY : R.Base Y) (hx : x ∈ (R.res U X).live)
    (hx' : x ∈ (R.over T).live) :
    ∃ D, ((R.res U X).cl {x},D) ∈ R.graph U X Y T := by
  obtain ⟨y,hy,hxy⟩ := (R.over T).exists_partner hx' (h.other_active hY).ge
  exact ⟨_, x,hx,y,hy,hxy,rfl,rfl⟩

lemma graph_left_two (h : R.Comp U T) (hX : R.Base X) (hY : R.Base Y) :
    ∃ a b c d, (a,c) ∈ R.graph U X Y T ∧ (b,d) ∈ R.graph U X Y T ∧ a ≠ b := by
  obtain ⟨x,hx,x',hx',hxx'⟩ := (R.res U X).rank_two_iff.mp (h.res_active hX).ge
  obtain ⟨hl,hl'⟩ := (R.res U X).pair_live hxx'
  obtain ⟨c,hc⟩ := h.graph_left hY hl hx.2
  obtain ⟨d,hd⟩ := h.graph_left hY hl' hx'.2
  exact ⟨_,_,_,_,hc,hd,((R.res U X).pair_cl_iff hl hl').mp hxx'⟩

lemma graph_rich (h : R.Comp U T) (hX : R.Base X) (hY : R.Base Y) :
    Fits (R.graph U X Y T) (R.graph U X Y T) := by
  apply fits_self (h.graph_left_two hX hY)
  obtain ⟨a,b,c,d,hc,hd,hab⟩ := h.graph_left_two hY hX
  exact ⟨c,d,a,b,(R.graph_swap).mpr hc,(R.graph_swap).mpr hd,hab⟩

end Comp

/-- A two-column choice followed by the stated guarantee on the remaining two rows. -/
def Select (X Y T V : Set α) (P : Set α → Set α → Prop) : Prop :=
  ∃ x ∈ X, ∃ x' ∈ X, ∃ y ∈ Y, ∃ y' ∈ Y, x ≠ x' ∧ y ≠ y' ∧
    R.over T {x,y} = 2 ∧ R.over V {x',y'} = 2 ∧ P (X \ {x,x'}) (Y \ {y,y'})

/-- Both remainders are bases after the lower layer is contracted. -/
def Preserve (U X Y T V : Set α) : Prop :=
  R.Select X Y T V (fun X' Y' ↦ (R.over U).Base X' ∧ (R.over U).Base Y')

lemma preserve_of_fits (hX : R.Base X) (hY : R.Base Y) (hU : R U = 2)
    (h : Fits (R.graph U X Y T) (R.graph U X Y V)) :
    R.Preserve U X Y T V := by
  obtain ⟨a,b,c,d,⟨x,hx,y,hy,hxy,hxc,hyc⟩,⟨x',hx',y',hy',hxy',hxc',hyc'⟩,hab,hcd⟩ := h
  have hxx' := ((R.res U X).pair_cl_iff hx hx').mpr
    (show (R.res U X).cl {x} ≠ (R.res U X).cl {x'} by rw [hxc,hxc']; exact hab)
  have hyy' := ((R.res U Y).pair_cl_iff hy hy').mpr
    (show (R.res U Y).cl {y} ≠ (R.res U Y).cl {y'} by rw [hyc,hyc']; exact hcd)
  obtain ⟨ha,hb,hnx,hbx⟩ := (R.res_pair_iff hX hU).mp hxx'
  obtain ⟨hc,hd,hny,hby⟩ := (R.res_pair_iff hY hU).mp hyy'
  exact ⟨x,ha,x',hb,y,hc,y',hd,hnx,hny,hxy,hxy',hbx,hby⟩

/-- Three candidate complements always contain two compatible ones. -/
theorem three_complements (hX : R.Base X) (hY : R.Base Y) (hT : R.Comp U T)
    (hV : R.Comp U V) (hW : R.Comp U W) :
    R.Preserve U X Y T V ∨ R.Preserve U X Y T W ∨ R.Preserve U X Y V W := by
  rcases fits_three (hT.graph_rich hX hY) (hV.graph_rich hX hY) (hW.graph_rich hX hY)
    with h | h | h
  · exact Or.inl (R.preserve_of_fits hX hY hT.low h)
  · exact Or.inr (Or.inl (R.preserve_of_fits hX hY hT.low h))
  · exact Or.inr (Or.inr (R.preserve_of_fits hX hY hT.low h))

end Rank
end Rota.Delta
