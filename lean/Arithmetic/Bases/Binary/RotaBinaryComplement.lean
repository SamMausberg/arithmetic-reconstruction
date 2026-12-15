import Arithmetic.Bases.Binary.RotaBinaryFour

/-!
# Complementary blocking supports

The forbidden four-position pattern survives pinning all other positions.
Consequently every matching index belongs to exactly one support at the ends
of an edge. A triangle of mismatches would force three conflicting decisions.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι : Type*} [DecidableEq ι] {R : Rank (Side ι)} {I J K : Finset ι}
variable {w u : Word ι} {a b c k i j : ι} {h : ℕ}

omit [DecidableEq ι] in
theorem score_add_miss (I : Finset ι) (u w : Word ι) :
    score I u w + (I.filter (fun x ↦ w x ≠ u x)).card = I.card :=
  filter_card_add_filter_neg_card_eq_card _

theorem Low.misses (hw : Low R I u h w) :
    (I.filter (fun x ↦ w x ≠ u x)).card = h + 1 := by
  have := score_add_miss I u w
  have := hw.even
  have := hw.near
  omega

private theorem low_restrict (hw : Low R I u h w) (hJ : J ⊆ I)
    (h4 : J.card = 4) (h1 : score J u w = 1) :
    ∃ P : Rank (Side ι), Low P J u 2 w ∧
      ∀ i ∈ J, ∀ j ∈ J, Linked R I w i j → Linked P J w i j := by
  obtain ⟨P, hv, he⟩ := hw.valid.minor hw.feas hJ
  refine ⟨P, ⟨hv, h4, ?_, (he w (fun _ _ _ ↦ rfl)).mpr hw.feas, by omega⟩, ?_⟩
  · intro v hf hmid
    let z : Word ι := fun x ↦ if x ∈ J then v x else w x
    have hs : ∀ x ∈ J, v x = z x := fun x hx ↦ by simp [z, hx]
    have ht : ∀ x ∈ I, x ∉ J → z x = w x := fun x _ hx ↦ by simp [z, hx]
    have hg := hw.avoids z ((he z ht).mp (hf.congr hs))
    have := score_restrict hJ ht u
    have := score_congr u hs
    have := hw.near
    omega
  · intro i hi j hj hl
    refine ⟨hl.1, (he _ ?_).mpr hl.2⟩
    intro x _ hx
    have hxi : x ≠ i := fun eq ↦ hx (eq.symm ▸ hi)
    have hxj : x ≠ j := fun eq ↦ hx (eq.symm ▸ hj)
    rw [flip_other _ hxj, flip_other _ hxi]

theorem Low.no_common_match (hw : Low R I u h w) (ha : a ∈ I) (hb : b ∈ I)
    (ha' : w a ≠ u a) (hb' : w b ≠ u b) (hab : Linked R I w a b)
    (hk : k ∈ I) (hk' : w k = u k) (hak : Linked R I w a k)
    (hbk : Linked R I w b k) : False := by
  have hpos : 0 < score I u w := card_pos.mpr ⟨k, mem_filter.mpr ⟨hk, hk'⟩⟩
  have hex : ∃ c ∈ I, w c ≠ u c ∧ a ≠ c ∧ b ≠ c := by
    by_contra! hn
    have hsub : I.filter (fun x ↦ w x ≠ u x) ⊆ {a,b} := by
      intro x hx
      obtain ⟨hxI, hx'⟩ := mem_filter.mp hx
      by_cases hax : a = x
      · simp [hax]
      · have := hn x hxI hx' hax
        simp [this]
    have hle := (card_le_card hsub).trans card_le_two
    rw [hw.misses] at hle
    have := hw.near
    omega
  obtain ⟨c, hc, hc', hac, hbc⟩ := hex
  have hck : c ≠ k := fun eq ↦ hc' (eq.symm ▸ hk')
  let J : Finset ι := {a,b,c,k}
  have hsub : J ⊆ I := insert_subset ha (insert_subset hb
    (insert_subset hc (singleton_subset_iff.mpr hk)))
  have h4 : J.card = 4 := by simp [J, hab.1, hac, hak.1, hbc, hbk.1, hck]
  have h1 : score J u w = 1 := by simp [score, J, filter_insert, filter_singleton, ha', hb', hc', hk']
  obtain ⟨P, hp, he⟩ := low_restrict hw hsub h4 h1
  have q : Quad J a b c k := ⟨by simp [J], by simp [J], by simp [J], by simp [J],
    hab.1, hac, hak.1, hbc, hbk.1, hck⟩
  exact hp.four q ha' hb' hc' hk' (he _ q.ha _ q.hb hab)
    (he _ q.ha _ q.hk hak) (he _ q.hb _ q.hk hbk)

private theorem low_match_choice (hw : Low R I u h w) (ha : a ∈ I) (hb : b ∈ I)
    (ha' : w a ≠ u a) (hb' : w b ≠ u b) (hab : Linked R I w a b)
    (hk : k ∈ I) (hk' : w k = u k) :
    Linked R I w a k ↔ ¬ Linked R I w b k := by
  refine ⟨hw.no_common_match ha hb ha' hb' hab hk hk', ?_⟩
  intro hno
  have hh : k ∈ links R I w a ∪ links R I w b := by
    rw [hw.cover ha hb ha' hb' hab]; exact hk
  rcases mem_union.mp hh with hh | hh
  · exact (mem_links.mp hh).2
  · exact (hno (mem_links.mp hh).2).elim

theorem Low.disjoint (hw : Low R I u h w) (ha : a ∈ I) (hb : b ∈ I)
    (ha' : w a ≠ u a) (hb' : w b ≠ u b) (hab : Linked R I w a b) :
    Disjoint (links R I w a) (links R I w b) := by
  rw [disjoint_left]
  intro c hca hcb
  obtain ⟨hc, hac⟩ := mem_links.mp hca
  have hbc := (mem_links.mp hcb).2
  by_cases hc' : w c = u c
  · exact hw.no_common_match ha hb ha' hb' hab hc hc' hac hbc
  have hpos : 0 < score I u w := by
    have hsub : ({a,b,c} : Finset ι) ⊆ I.filter (fun x ↦ w x ≠ u x) :=
      insert_subset (mem_filter.mpr ⟨ha, ha'⟩) (insert_subset (mem_filter.mpr ⟨hb, hb'⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hc, hc'⟩)))
    have h3 : ({a,b,c} : Finset ι).card = 3 := by simp [hab.1, hac.1, hbc.1]
    have hle := card_le_card hsub
    rw [hw.misses, h3] at hle
    have := hw.near
    omega
  obtain ⟨k, hk'⟩ := card_pos.mp hpos
  obtain ⟨hk, he⟩ := mem_filter.mp hk'
  have habk := low_match_choice hw ha hb ha' hb' hab hk he
  have hack := low_match_choice hw ha hc ha' hc' hac hk he
  have hbck := low_match_choice hw hb hc hb' hc' hbc hk he
  tauto

theorem Low.same_links (hw : Low R I u h w) (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (ha' : w a ≠ u a) (hb' : w b ≠ u b) (hc' : w c ≠ u c)
    (hab : Linked R I w a b) (hac : Linked R I w a c) :
    links R I w b = links R I w c := by
  have dab := hw.disjoint ha hb ha' hb' hab
  have dac := hw.disjoint ha hc ha' hc' hac
  ext x
  constructor
  · intro hx
    have hxi := (mem_links.mp hx).1
    rw [← hw.cover ha hc ha' hc' hac] at hxi
    exact (mem_union.mp hxi).resolve_left (fun h ↦ disjoint_left.mp dab h hx)
  · intro hx
    have hxi := (mem_links.mp hx).1
    rw [← hw.cover ha hb ha' hb' hab] at hxi
    exact (mem_union.mp hxi).resolve_left (fun h ↦ disjoint_left.mp dac h hx)

end Rota.Binary
