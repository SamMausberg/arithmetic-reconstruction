import Arithmetic.Bases.Packing.RotaCoreCross

/-! A minimal admissible common contraction. At this choice any negative
slack at a small-corank set is bounded below by the slack on its union
with the common contraction. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular
variable {α β ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {p : α → β} {c a : α → ι} {E I A : Set ι}
    {D R F X : Set α} {U : Set β} {n d t : ℕ}

lemma crossing_bound (h : Input M c n) (r : Groups E I A n t) (s : Near p c U E n d t)
    (hf : potential M c E I A D a F ≤ (I.ncard + E.ncard)*n)
    (hx : potential M c E I A D a X ≤ (I.ncard + E.ncard)*n)
    (hf' : n-rk M F < E.ncard+d) (hx' : n-rk M X < E.ncard+d) :
    n-rk M (F ∩ X) ≤ 4*(E.ncard+d) := by
  obtain ⟨_,hu,hp⟩ := r.count s
  apply Nat.le_of_mul_le_mul_left _ (show 0 < I.ncard by omega)
  refine le_trans (h.outside _ _) ?_
  rw [Set.diff_inter]
  have hmul : (I.ncard+E.ncard)*(E.ncard+d) ≤ 2*I.ncard*(E.ncard+d) :=
    Nat.mul_le_mul_right _ (by omega)
  have hh := (small_value h r s hf).1.trans
    ((Nat.mul_le_mul_left (I.ncard+E.ncard) hf'.le).trans hmul)
  have hk := (small_value h r s hx).1.trans
    ((Nat.mul_le_mul_left (I.ncard+E.ncard) hx'.le).trans hmul)
  apply le_trans (ncard_union_le _ _)
  rw [show I.ncard*(4*(E.ncard+d)) = 2*I.ncard*(E.ncard+d) + 2*I.ncard*(E.ncard+d) by ring]
  omega

def MinimalAt (M : Matroid α) (c : α → ι) (E I A : Set ι) (D : Set α)
    (a : α → ι) (F : Set α) (n d : ℕ) : Prop :=
  ∀ X, n-rk M X < E.ncard+d →
    potential M c E I A D a X < (I.ncard + E.ncard)*n →
    potential M c E I A D a (F ∪ X) ≤ potential M c E I A D a X

theorem choose_core [Fintype β] (h : Input M c n) (g : Geometry M p n d)
    (r : Groups E I A n t) (s : Near p c U E n d t)
    (i : Initial p c U E A D a) :
    ∃ F R, n-rk M F < E.ncard+d ∧ Reserve M c F R ∧
      MinimalAt M c E I A (D \ R) a F n d := by
  let ok (X : Set α) : Prop := n-rk M X < E.ncard+d ∧ ∃ S, Reserve M c X S ∧
    potential M c E I A (D \ S) a X ≤ (I.ncard + E.ncard)*n
  have ho : ok Set.univ := by
    refine ⟨by rw [h.rk]; have := s.pos; omega,∅,reserve_empty M c,?_⟩
    rw [potential_expand _ _ _ _ _ _ _ _ (r.count s).1]
    simp [value,gain,h.rk]
  let P := Finset.univ.filter ok
  have hp : P.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩⟩
  obtain ⟨F,hF,hmin⟩ := P.exists_min_image Set.ncard hp
  obtain ⟨hf,R,re,hfr⟩ := (Finset.mem_filter.mp hF).2
  refine ⟨F,R,hf,re,?_⟩
  intro X hx hv
  have sub := potential_sub M c E I A (D \ R) a F X
  by_contra! hno
  obtain ⟨S,hs,rs⟩ := re.extend h (Set.inter_subset_left (t := X))
  have hd : D \ S ⊆ D \ R := fun _ h ↦ ⟨h.1,fun hr ↦ h.2 (hs hr)⟩
  have hu := potential_mono M c E I A a (F ∩ X) hd
  have hl : potential M c E I A (D \ S) a (F ∩ X) < (I.ncard + E.ncard)*n := by omega
  have hb := crossing_bound h r s hfr hv.le hf hx
  have hsm := no_crossing h g r s i rs hl hb
  have ht := hmin (F ∩ X) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsm,S,rs,hl.le⟩)
  have he := Set.eq_of_subset_of_ncard_le (show F ∩ X ⊆ F from inter_subset_left) ht
  rw [he] at sub
  omega

end Rota.Concentrated
