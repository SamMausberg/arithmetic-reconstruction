import Arithmetic.Bases.Exchanges.RotaRouteLeaf
import Arithmetic.Bases.Exchanges.RotaRouteChanges
import Arithmetic.Bases.Exchanges.RotaRouteReserve

/-! # Assigning and executing offers in the bounded-multiplicity case -/

noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H W : Set α} {x y z : α}

variable [Fintype α] [Fintype ι] {o : Option ι}
namespace Data
variable (h : Data M c p P n d μ W)
include h

lemma avoids (hY : Layout c Y) (hT : ∀ k ∈ T, Y k j = X k j)
    (hgoal : Aim M Y j T H) (ho : x ∉ H) (hnew : p x ∉ seen p X j) :
    p x ∉ seen p Y j := by
  rcases hgoal with hs|⟨k,hk,hs⟩
  · exact h.not_seen (fun he ↦ ho (hs he))
  rintro ⟨r,hr⟩
  by_cases hne : r = k
  · subst r
    change p (Y k j) = p x at hr
    rw [hT k hk] at hr
    exact hnew ⟨k,hr⟩
  exact ho (hs (h.closure_alias hr.symm (mem_rest hY hne _)))

lemma step (hX : Layout c X) (hc : Clean p X) (hY : Layout c Y) (hy : Clean p Y)
    (hp : ¬ P i j) (hp' : ¬ P i l)
    (hlj : l ≠ j) (hmj : m ≠ j) (hml : m ≠ l)
    (haj : a ≠ j) (hal : a ≠ l) (ham : a ≠ m)
    (ch : Choice p P X j i l m s a) (hnew : p (X i l) ∉ seen p X j)
    (hl : ∀ k, Y k l = X k l) (hm : ∀ k, Y k m = X k m) (ha : ∀ k, Y k a = X k a)
    (hj : Y i j = X i j) (hi : active M Y j i)
    (ht : ∀ k ∈ T, ¬ active M Y j k) (he : ∀ k ∈ T, Y k j = X k j)
    (hg : Aim M Y j T H) (ho : X i l ∉ H) :
    ∃ Z, Four.Step M c P (Clean p) X Y Z S T j i l m a s := by
  obtain ⟨Z,hZ⟩ := (ch.transport hj hl hm ha).perform hY hy hp hp' hlj hmj hml haj hal ham
  have hn : p (Y i l) ∉ seen p Y j := by rw [hl]; exact h.avoids hY he hg ho hnew
  refine ⟨Z,⟨⟨hZ.layout,hZ.fixed,fun k _ hk ↦ hZ.same k hk⟩,hZ.clean hy hn,
    h.gain hY hZ.layout hZ.apart hi hg (by rw [hZ.value,hl]; exact ho),?_,
    hZ.score_eq hlj hmj hml haj hal ham,
    h.debt hX hc hp' hl hZ.first.keep hZ.first.cover,
    h.debt hX hc ch.free hm hZ.second.keep hZ.second.cover,?_⟩⟩
  · exact fun k hk ↦ hZ.apart k (fun e ↦ ht k hk (e.symm ▸ hi))
  · rcases hZ.third with hs|⟨hq,hb⟩
    · exact ⟨fun hh ↦ (hh.ne (congrArg (rk M) (same_col hs))).elim⟩
    exact h.debt hX hc hq ha hb.keep hb.cover

lemma trim (hX : Layout c X) {U : Set (ι × ι)}
    (hc : U.ncard = 1000003*n)
    (ho : ∀ b ∈ U, X b.1 b.2 ∉ screen M X j o) :
    1000002*n ≤ {b ∈ U | p (X b.1 b.2) ∉ seen p X j}.ncard := by
  let A := {b ∈ U | p (X b.1 b.2) ∈ seen p X j}
  have hA : A.ncard ≤ n := by
    cases o with
    | none =>
      have he : A = ∅ := Set.eq_empty_of_forall_notMem (fun b hb ↦ h.not_seen (ho b hb.1) hb.2)
      simp [he]
    | some k =>
      refine le_trans (Set.ncard_le_ncard_of_injOn (Function.uncurry X)
        (t := {x | p x = p (X k j)}) ?_ hX.1.1.injOn) ((h.mult _).trans (by have := h.low; omega))
      intro b hb
      obtain ⟨t,ht⟩ := hb.2
      by_cases he : t = k
      · subst t
        exact ht.symm
      exact (ho b hb.1 (h.closure_alias ht.symm (mem_rest hX he _))).elim
  have hd : U \ A ⊆ {b ∈ U | p (X b.1 b.2) ∉ seen p X j} :=
    fun _ hb ↦ ⟨hb.1,fun he ↦ hb.2 ⟨hb.1,he⟩⟩
  exact le_trans (by have := Set.ncard_le_ncard_diff_add_ncard U A; omega)
    (Set.ncard_le_ncard hd)

theorem support (hc : Clean p X) (hwc : Guard M P W X) (R : Four.Reserve M c P X n d) :
    ∃ L B, Four.Support M c P (Clean p) X n L B := by
  obtain ⟨L,hL,hdis⟩ := R.lists h.ground
  choose U f V hu using h.choices R.layout
  let B : Four.Routes ι := ⟨U,f,V⟩
  let D (j : ι) (o : Option ι) := {b ∈ L j o | p (X b.1 b.2) ∉ seen p X j}
  have hfan : Four.Fan n (Four.mark M X P n) D B := by
    refine ⟨?_,?_,?_,fun j _ _ i l _ ↦ (hu j i l).many,
      fun j _ _ i l _ ↦ (hu j i l).inj,fun j _ _ i l _ ↦ (hu j i l).other,
      fun j _ _ i l _ ↦ (hu j i l).many',fun j _ _ i l _ ↦ (hu j i l).other'⟩
    · intro j o hflag
      exact h.trim (o := o) R.layout (hL j o hflag).1
        (fun _ hb ↦ ((hL j o hflag).2 hb).2.2.2)
    · intro j o hf i l hmem
      exact ((hL j o hf).2 hmem.1).1
    · intro j o k ho hk he
      exact (hdis j o k ho hk he).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  refine ⟨D,B,hfan,?_,?_,?_⟩
  · intro j o i l hf hmem
    exact ((hL j o hf).2 hmem.1).2.1
  · intro Y S T j H hy hcl hf
    exact h.leaf hy hcl (hwc.update R.layout hy hf)
  · intro Y S T j i l m a o hf hmem hmu hav hy hcl _ hl hm ha hj hi ht he hg
    obtain ⟨hlj,hp,hp',ho⟩ := (hL j o hf).2 hmem.1
    obtain ⟨hmj,hml⟩ := (hu j i l).other m hmu
    obtain ⟨haj,hal,ham⟩ := (hu j i l).other' m hmu a hav
    exact h.step R.layout hc hy hcl hp hp' hlj hmj hml haj hal ham
      ((hu j i l).choice m hmu a hav) hmem.2 hl hm ha hj hi ht he hg ho

end Data

end Rota.Girth.Route
