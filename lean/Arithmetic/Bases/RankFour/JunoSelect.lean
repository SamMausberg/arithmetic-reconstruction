import Arithmetic.Bases.RankFour.JunoExchange

/-! Two-line selection and the common point excluded by a crossed matching. -/

noncomputable section
open Set
namespace Rota.Juno
open Rota.Delta

variable {α : Type*} [Finite α] {Q P S M : Rank α}
  {D X Y F G L K : Set α} {a b u v w x y z : α}

omit [Finite α] in
lemma grows {A : Set α} (hz : z ∉ Q.cl A) : Q A + 1 ≤ Q (insert z A) := by
  change ¬ Q (insert z A) = Q A at hz
  have := Q.mono (subset_insert z A)
  omega

lemma close_eq {A B : Set α} {k : ℕ} (hA : Q A ≤ k)
    (hB : Q B = k) (hs : B ⊆ Q.cl A) : Q.cl B = Q.cl A := by
  have hm := Q.mono hs
  rw [Q.cl_rank] at hm
  exact (Q.cl_eq hs (by rw [Q.cl_rank]; omega)).trans (Q.cl_closed _)

omit [Finite α] in
lemma add_third (h : Q {x,y} = 2) (hz : z ∉ Q.cl {x,y}) : Q {z,x,y} = 3 := by
  have hl := grows hz
  have hu := Q.insert_le {x,y} z
  omega

omit [Finite α] in
lemma third_outside (h : Q {z,x,y} = 3) : z ∉ Q.cl {x,y} := by
  change ¬ Q {z,x,y} = Q {x,y}
  have := Q.pair x y
  omega

omit [Finite α] in
lemma last_outside (h : Q {x,y,z} = 3) : z ∉ Q.cl {x,y} :=
  third_outside (by rw [show ({z,x,y} : Set α) = {x,y,z} by ext; simp; tauto]; exact h)

omit [Finite α] in
lemma over_outside (ha : a ∈ Q.live) (hs : Links Q S a) (he : Q S.live ≤ 2) :
    a ∉ Q.cl S.live := by
  have h := Q.over_add {a} S.live
  rw [singleton_union,show Q {a} = 1 from ha,hs.2] at h
  change ¬ Q (insert a S.live) = Q S.live
  omega

lemma forbidden (h : Q {a,b,u} = 3)
    (pa : Links Q P a) (pb : Links Q P b)
    (sa : Links Q S a) (sb : Links Q S b)
    (hpu : u ∈ Q.cl P.live) (hsu : u ∈ Q.cl S.live)
    (hbad : ¬ Fill Q P S a b) (hx : x ∈ P.live) (hx' : x ∈ Q.live)
    (hu : u ∈ Q.live) : Q {x,u} = 2 := by
  obtain ⟨ha,hb⟩ := Q.pair_live (triple_pair h)
  obtain ⟨A,A',C,D',hA,hC,ea,eb⟩ :=
    crossed (rich pa sa) (rich pb sb) (fun hf ↦ hbad (fill_of_fits ha hb hf))
  have hs := obstruction h sa sb pa pb hpu (fun hf ↦ hbad (fill_flip hf))
  have hh := Q.over_le {a} S.live
  rw [sa.2] at hh
  by_contra hn
  have hxle : x ∈ Q.cl S.live := by
    have hm : Q.cl {x} = Q.cl {u} := Q.cl_congr hx' hu hn
    have hxp : x ∈ Q.cl {u} := hm ▸ Q.subset_cl _ (mem_singleton x)
    exact (Q.cl_closed _).subset (Q.cl_mono (singleton_subset_iff.mpr hsu) hxp)
  obtain ⟨y,hy,hxy⟩ := Q.exists_partner hx' hh
  have he := close_eq hs hxy (pair_subset_iff.mpr ⟨hxle,Q.subset_cl _ hy⟩)
  have e₁ : (P.cl {x},S.cl {y}) ∈ edges Q P S a :=
    ⟨x,hx,y,hy,(rank_pair_over ha).mpr (add_third hxy (by rw [he]; exact over_outside ha sa hs)),rfl,rfl⟩
  have e₂ : (P.cl {x},S.cl {y}) ∈ edges Q P S b :=
    ⟨x,hx,y,hy,(rank_pair_over hb).mpr (add_third hxy (by rw [he]; exact over_outside hb sb hs)),rfl,rfl⟩
  rw [ea] at e₁
  rw [eb] at e₂
  simp only [mem_insert_iff,mem_singleton_iff,Prod.mk.injEq] at e₁ e₂
  grind

lemma two_picks (hF : 0 < P F) (hG : 0 < P G) (h : 2 ≤ P (F ∪ G)) :
    ∃ x ∈ F, ∃ y ∈ G, P {x,y} = 2 := by
  obtain ⟨x,hx,hx'⟩ := P.rank_pos_iff.mp hF
  obtain ⟨y,hy,hy'⟩ := P.rank_pos_iff.mp hG
  obtain ⟨t,ht,hxt⟩ := P.exists_partner hx' h
  rcases ht with ht|ht
  · by_cases hxy : P {x,y} = 2
    · exact ⟨x,hx,y,hy,hxy⟩
    have he := P.cl_congr hx' hy' hxy
    have ht' := (P.pair_live hxt).2
    refine ⟨t,ht,y,hy,(P.pair_cl_iff ht' hy').mpr ?_⟩
    rw [← he]
    exact ((P.pair_cl_iff hx' ht').mp hxt).symm
  · exact ⟨x,hx,t,ht,hxt⟩

omit [Finite α] in
lemma transverse (hf : Q F ≤ 2) (hl : Q L = 2)
    (hz : z ∈ F) (hz' : z ∈ L) (hg : z ∉ Q.cl G)
    (hw : w ∈ F) (hw' : w ∉ Q.cl L) : Q.over (F ∩ G) L = 2 := by
  have h := Q.sub F ((F ∩ G) ∪ L)
  have h₁ := Q.mono (show insert z (F ∩ G) ⊆ F ∩ ((F ∩ G) ∪ L) by
    rw [insert_subset_iff]
    exact ⟨⟨hz,Or.inr hz'⟩,subset_inter inter_subset_left subset_union_left⟩)
  have h₂ := Q.mono (show insert w L ⊆ F ∪ ((F ∩ G) ∪ L) from
    insert_subset_iff.mpr ⟨Or.inl hw,subset_union_right.trans subset_union_right⟩)
  have h₃ := grows (show z ∉ Q.cl (F ∩ G) from fun he ↦ hg (Q.cl_mono inter_subset_right he))
  have h₄ := grows hw'
  have h₅ := Q.over_add (F ∩ G) L
  have h₆ := Q.over_le (F ∩ G) L
  omega

lemma away_rank (hX : M.Base X) (D : Set α) :
    (M.over D).over F L ≤ M.res L X Fᶜ := by
  have h₁ := M.res_diff hX (show X ∩ F ⊆ X from inter_subset_left) L
  rw [M.over_over]
  have h₂ := M.over_anti (show X ∩ F ⊆ D ∪ F from inter_subset_right.trans subset_union_right) L
  have h₃ := (M.res L X).mono (show X \ (X ∩ F) ⊆ Fᶜ by intro x; simp)
  omega

omit [Finite α] in
lemma over_positive (hu : u ∈ L) (hu' : u ∉ Q.cl F) : 0 < Q.over F L := by
  have h := grows hu'
  have h' := Q.over_add F L
  have h'' := Q.mono (show insert u F ⊆ F ∪ L from
    insert_subset_iff.mpr ⟨Or.inr hu,subset_union_left⟩)
  omega

lemma choose_away (hX : M.Base X) (D : Set α) (hf : M.over D F ≤ 2)
    (hl : M.over D L = 2)
    (hz : z ∈ F) (hz' : z ∈ (M.over D).cl L) (hg : z ∉ (M.over D).cl G)
    (hw : w ∈ F) (hw' : w ∉ (M.over D).cl L) :
    ∃ x ∉ F, ∃ y ∉ G, M.res L X {x,y} = 2 := by
  have hf' : 0 < (M.over D).over F L := by
    have h₁ := grows hw'
    have h₂ := (M.over D).mono (show insert w L ⊆ F ∪ L from
      insert_subset_iff.mpr ⟨Or.inl hw,subset_union_right⟩)
    have h₃ := (M.over D).over_add F L
    omega
  have he (T : Set α) :
      (M.over D).over T L = (M.over D).over T ((M.over D).cl L) := by
    let Q := M.over D
    have h₁ := Q.extend_eq (Q.subset_cl L) (Q.cl_rank L).symm T
    rw [union_comm L, union_comm (Q.cl L)] at h₁
    have h₂ := Q.over_add T L
    have h₃ := Q.over_add T (Q.cl L)
    change Q.over T L = Q.over T (Q.cl L)
    omega
  have hg' : 0 < (M.over D).over G L := by
    rw [he]; exact over_positive hz' hg
  have hr : 2 ≤ M.res L X (Fᶜ ∪ Gᶜ) := by
    rw [← compl_inter]
    apply le_trans _ (away_rank hX D)
    rw [he]
    exact (transverse hf ((M.over D).cl_rank L |>.trans hl) hz hz' hg hw
      (by rw [Rank.cl_closed]; exact hw')).ge
  exact two_picks (hf'.trans_le (away_rank hX D)) (hg'.trans_le (away_rank hX D)) hr

end Rota.Juno
