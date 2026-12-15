import Arithmetic.Bases.RepeatedPoints.RotaFullHalves

/-! Simultaneous pruning, private reserves, and the final choice of gap halves. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth Pruning Pruning.Zone

theorem flats (β ι : Type*) [Fintype β] [Fintype ι] : FlatsAssertion β ι := by
  intro M B n d L h k m hp hi hm hr hg hb size buffer active oldGap groups
  have hr' : rk M univ = n := by
    rw [rk,M.eRk_univ_eq,hr,ENat.toNat_coe]
  let Z : Zone β ι n d L h k m :=
    ⟨M,B,size,buffer,active,oldGap,hp,hi,hm,hr',hg,hb,groups⟩
  obtain ⟨F,D,s,hs⟩ := Z.optimal
  choose P ha hd hc ht using s.pair hs
  refine ⟨Z.A F D,F,Z.W F,D,Z.adjust P,fun r i hh => hh.1,s.retained,
    s.flat,s.high,?_,s.marks,?_,s.reserved,?_,fun i => (s.reserve i).spans,
    Z.changes hc,fun _ _ hh => s.eligible hh,?_,?_⟩
  · intro p hw hx r
    exact Classical.byContradiction (fun he => hx ⟨hw,r,he⟩)
  · exact fun i => (s.reserve i).inside.trans diff_subset
  · intro i
    have := s.high (Z.buffer i).1.1
    exact (s.reserve i).count.trans (by omega)
  · rintro ⟨r,a⟩ G hG hf hv hn
    exact ht r a G hG hf ((Z.keep_other r a).trans hv)
      ((protect (ha r) (hd r) a).trans hv) hn
  · rintro ⟨r,a⟩ G _ _ hv hn
    exact s.low ((Z.keep_other r a).trans hv) hn

end Rota.Full
