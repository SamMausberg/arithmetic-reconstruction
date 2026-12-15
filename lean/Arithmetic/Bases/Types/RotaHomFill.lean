import Arithmetic.Bases.Types.RotaHomCarrier

/-!
# Filling cycles of partial matchings

The reserve is a fixed matching. If one additional edge meets at most d
members of the reserve, cycles on k-edge matchings fill whenever there
are more than kd reserved edges.
-/

noncomputable section
namespace Rota.Hall
open scoped Classical
variable {α β γ : Type*}

def Safe (R : α → α → Prop) (s : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, R x y → x = y

def Room (R : α → α → Prop) (d k : ℕ) (U : Finset α) : Prop :=
  ∃ B ⊆ U, k*d < B.card ∧ Safe R B ∧ ∀ x, (B.filter (R x)).card ≤ d

def Supported (R : α → α → Prop) (U : Finset α) (k : ℕ) (z : Chain α) : Prop :=
  ∀ s, z s ≠ 0 → s.card = k ∧ s ⊆ U ∧ Safe R s

variable {R : α → α → Prop} {s t U V : Finset α} {z : Chain α} {d k : ℕ}

lemma Safe.subset (h : Safe R t) (hst : s ⊆ t) : Safe R s :=
  fun x hx y hy => h x (hst hx) y (hst hy)

lemma Safe.add (h : Safe R s) (sym : ∀ x y, R x y → R y x)
    {x : α} (hx : ∀ y ∈ s, ¬ R x y) : Safe R (insert x s) := by
  intro u hu v hv hr
  rcases Finset.mem_insert.mp hu with hux|hu' <;> rcases Finset.mem_insert.mp hv with hvx|hv'
  · exact hux.trans hvx.symm
  · exact False.elim (hx _ hv' (hux ▸ hr))
  · exact False.elim (hx _ hu' (hvx ▸ sym _ _ hr))
  · exact h _ hu' _ hv' hr

lemma Supported.mono (hz : Supported R V k z) (hs : V ⊆ U) : Supported R U k z :=
  fun s h => ⟨(hz s h).1,(hz s h).2.1.trans hs,(hz s h).2.2⟩

lemma Supported.add {w : Chain α} (hz : Supported R U k z) (hw : Supported R U k w) :
    Supported R U k (z+w) := by
  intro s h
  by_cases he : z s = 0
  · exact hw s (by simpa [he] using h)
  · exact hz s he

private def away (R : α → α → Prop) (x : α) (U : Finset α) : Finset α :=
  U.filter (fun y => ¬ R x y)

private lemma room_away (h : Room R d (k+1) U) (x : α) :
    Room R d k (away R x U) := by
  obtain ⟨B,hb,hcard,hs,hdeg⟩ := h
  have he := Finset.filter_card_add_filter_neg_card_eq_card (s := B) (R x)
  have hl : k*d < (away R x B).card := by
    have := hdeg x
    unfold away
    rw [Nat.add_mul,one_mul] at hcard
    omega
  have hsub : away R x B ⊆ B := Finset.filter_subset _ _
  exact ⟨away R x B,Finset.filter_subset_filter _ hb,hl,hs.subset hsub,
    fun y => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg y)⟩

private lemma supported_link (hz : Supported R U (k+1) z) (x : α) :
    Supported R (away R x U) k (link x z) := by
  intro s h
  have hx : x ∉ s := by intro he; simp [link,he] at h
  have hi := hz (insert x s) (by simpa [link,hx] using h)
  have hsub := Finset.subset_insert x s
  refine ⟨by simpa [Finset.card_insert_of_notMem hx] using hi.1, ?_, hi.2.2.subset hsub⟩
  intro y hy
  refine Finset.mem_filter.mpr ⟨hi.2.1 (hsub hy),?_⟩
  intro he
  have hxy := hi.2.2 x (Finset.mem_insert_self _ _) y (hsub hy) he
  exact hx (hxy.symm ▸ hy)

private lemma supported_cone (sym : ∀ x y, R x y → R y x) {x : α} (hu : x ∈ U)
    (hz : Supported R (away R x U) k z) : Supported R U (k+1) (cone x z) := by
  intro s h
  obtain ⟨hx,hz'⟩ := cone_mem h
  obtain ⟨hc,hs,hr⟩ := hz _ hz'
  have he := Finset.card_erase_add_one hx
  refine ⟨by omega,?_,?_⟩
  · exact (Finset.insert_erase hx) ▸
      Finset.insert_subset hu (hs.trans (Finset.filter_subset _ _))
  · have hr' := hr.add sym (x := x) (fun _ hy => (Finset.mem_filter.mp (hs hy)).2)
    rwa [Finset.insert_erase hx] at hr'

variable [Fintype α]

private lemma fill_easy (h : Room R d k U) (easy : k = 0 ∨ Safe R U)
    (hz : Supported R U k z) (hb : bd z = 0) :
    ∃ w, bd w = z ∧ Supported R U (k+1) w := by
  obtain ⟨B,hsub,hsize,-,-⟩ := h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  refine ⟨cone x z,by rw [bd_cone,hb,cone_zero,add_zero],?_⟩
  intro s he
  obtain ⟨hm,ha⟩ := cone_mem he
  obtain ⟨hc,hs,-⟩ := hz _ ha
  have hs' := Finset.insert_subset (hsub hx) hs
  rw [Finset.insert_erase hm] at hs'
  have he' := Finset.card_erase_add_one hm
  refine ⟨by omega,hs',?_⟩
  rcases easy with hzero|hu
  · have hsing : s = {x} := by
      have h0 : s.erase x = ∅ := Finset.card_eq_zero.mp (by omega)
      simpa [h0] using (Finset.insert_erase hm).symm
    subst s
    intro a ha b hb _
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  · exact hu.subset hs'

omit [Fintype α] in
private lemma erase_cycle (ref : ∀ x, R x x) {x : α} {w : Chain α}
    (hz : Supported R U k z) (hw : Supported R (away R x U) k w) :
    Supported R (U.erase x) k (z + (w + cone x (link x z))) := by
  intro s h
  have hx : x ∉ s := by
    intro hs
    have hw' : w s = 0 := by
      by_contra hn
      exact (Finset.mem_filter.mp ((hw s hn).2.1 hs)).2 (ref x)
    simp [cone,link,hs,hw',Finset.insert_erase hs,twice] at h
  have h' : (z+w) s ≠ 0 := by simpa [cone,hx] using h
  obtain ⟨hc,hu,hr⟩ := (hz.add (hw.mono (Finset.filter_subset _ _))) s h'
  exact ⟨hc,fun y hy => Finset.mem_erase.mpr ⟨fun e => hx (e ▸ hy),hu hy⟩,hr⟩

theorem matching_fill (ref : ∀ x, R x x) (sym : ∀ x y, R x y → R y x)
    (h : Room R d k U) (hz : Supported R U k z) (hb : bd z = 0) :
    ∃ w, bd w = z ∧ Supported R U (k+1) w := by
  induction U using Finset.strongInductionOn generalizing k z
  · rename_i U ih
    by_cases he : k = 0 ∨ Safe R U
    · exact fill_easy h he hz hb
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun he' => he (Or.inl he'))
    obtain ⟨B,hsub,hcard,hsafe,hdeg⟩ := h
    have hne : ¬ U ⊆ B := fun ht => he (Or.inr (hsafe.subset ht))
    obtain ⟨x,hx,hxb⟩ := Finset.not_subset.mp hne
    have hsmall : away R x U ⊂ U :=
      ⟨Finset.filter_subset _ _,fun sub => (Finset.mem_filter.mp (sub hx)).2 (ref x)⟩
    have hh : Room R d (k+1) U := ⟨B,hsub,hcard,hsafe,hdeg⟩
    have hcycle : bd (link x z) = 0 := by rw [← link_bd,hb]; ext; simp [link]
    obtain ⟨w,hw,hws⟩ := ih _ hsmall (room_away hh x) (supported_link hz x) hcycle
    have hh' : Room R d (k+1) (U.erase x) := ⟨B,fun y hy =>
      Finset.mem_erase.mpr ⟨fun e => hxb (e ▸ hy),hsub hy⟩,hcard,hsafe,hdeg⟩
    have hz' := erase_cycle ref hz hws
    have hb' : bd (z + (w + cone x (link x z))) = 0 := by
      rw [bd_add,bd_add,bd_cone,hw,hb,hcycle,cone_zero,add_zero,zero_add]
      ext; exact twice _
    obtain ⟨v,hv,hvs⟩ := ih _ (Finset.erase_ssubset hx) hh' hz' hb'
    refine ⟨v + cone x w,?_, (hvs.mono (Finset.erase_subset _ _)).add
      (supported_cone sym hx hws)⟩
    rw [bd_add,hv,bd_cone,hw,add_assoc]
    ext
    simp only [Pi.add_apply,twice,add_zero]

end Rota.Hall
