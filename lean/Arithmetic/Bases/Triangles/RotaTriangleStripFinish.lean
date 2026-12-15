import Arithmetic.Bases.Triangles.RotaTriangleStripSum
import Arithmetic.Bases.Triangles.RotaTrianglePeel

/-!
# Replacing the positive faces by the negative faces

For each pair, Latin uniqueness gives exactly one available copy of
its reference triangle. The signed identity then computes the final
multiplicity, which is one on each desired edge and zero otherwise.
-/
noncomputable section
open scoped Classical
namespace Rota.Triangle.Strip
open Set
variable {Γ τ η : Type*} [Fintype Γ] [Fintype τ] [Fintype η]
    {L P : Set (Tri Γ)} {T : τ → Tri Γ} {N : η → Tri Γ}

omit [Fintype Γ] in
lemma tally_square (sq : Square L) (hl : range T ⊆ L) (ht : Function.Injective T)
    (i : Fin 3) (x y : Γ) :
    tally T i x y = unit (pair (range T) i x y) := by
  rw [tally,sum_unit,unit]
  apply unique_count
  · exact fun u h ↦ ⟨T u,mem_range_self _,h⟩
  rintro ⟨_,⟨u,rfl⟩,hx,hy⟩
  refine ⟨u,⟨hx,hy⟩,?_⟩
  rintro v ⟨hv,hv'⟩
  exact ht ((sq i x y).unique ⟨hl (mem_range_self _),hv,hv'⟩
    ⟨hl (mem_range_self _),hx,hy⟩)

def keep (L P : Set (Tri Γ)) (T : τ → Tri Γ) := L \ (P ∪ range T)

def finish (L P : Set (Tri Γ)) (T : τ → Tri Γ) (N : η → Tri Γ) :
    (keep L P T) ⊕ η → Tri Γ := Sum.elim Subtype.val N

omit [Fintype Γ] [Fintype τ] in
lemma partition (sq : Square L) (hp : P ⊆ L) (ht : range T ⊆ L)
    (hd : Disjoint P (range T)) (i : Fin 3) (x y : Γ) :
    unit (pair (keep L P T) i x y) + unit (pair P i x y) + unit (pair (range T) i x y) = 1 := by
  obtain ⟨t,⟨htl,hx,hy⟩,hu⟩ := sq i x y
  have he (U : Set (Tri Γ)) (h : U ⊆ L) : pair U i x y ↔ t ∈ U := by
    constructor
    · rintro ⟨v,hv,hx',hy'⟩
      exact hu v ⟨h hv,hx',hy'⟩ ▸ hv
    exact fun h ↦ ⟨t,h,hx,hy⟩
  rw [he (keep L P T) diff_subset,he _ hp,he _ ht]
  by_cases h₁ : t ∈ P
  · have h₂ := disjoint_left.mp hd h₁
    simp [unit,keep,htl,h₁,h₂]
  by_cases h₂ : t ∈ range T <;> simp [unit,keep,htl,h₁,h₂]

lemma finish_count (sq : Square L) (hp : P ⊆ L) (ht : range T ⊆ L)
    (hd : Disjoint P (range T)) (hi : Function.Injective T) (i : Fin 3) (x y : Γ)
    (G R : Prop) (hr : R ↔ G ∧ pair P i x y) (hd' : ¬ G → pair P i x y)
    (hs : tally N i x y = unit R + tally T i x y) :
    tally (finish L P T N) i x y = unit G := by
  let U := keep L P T
  let F := (Subtype.val : U → Tri Γ)
  have hz : range F = U := Subtype.range_coe
  have hf : range F ⊆ L := by rw [hz]; exact diff_subset
  have h := tally_square sq hf (show Function.Injective F from Subtype.val_injective) i x y
  rw [hz] at h
  have hx := partition sq hp ht hd i x y
  have he : unit R + 1 = unit G + unit (pair P i x y) := by
    by_cases hg : G
    · by_cases h' : pair P i x y <;> simp [unit,hr,hg,h']
    · simp [unit,hr,hg,hd' hg]
  rw [tally,Fintype.sum_sum_type]
  change tally F i x y + tally N i x y = unit G
  rw [h,hs,tally_square sq ht hi]
  unfold U
  omega

variable {G : Graph Γ Γ Γ}

omit [Fintype Γ] in
private lemma tally_hit {i : Fin 3} {x y : Γ} {Q : Prop} (he : tally T i x y = unit Q)
    (t : τ) (hx : T t i = x) (hy : T t (i+1) = y) : Q := by
  by_contra hq
  rw [tally,sum_unit,unit,if_neg hq] at he
  exact ((Set.ncard_pos).mpr (show {t | T t i = x ∧ T t (i+1) = y}.Nonempty
    from ⟨t,hx,hy⟩)).ne he.symm

omit [Fintype Γ] in
private lemma tally_unique {i : Fin 3} {x y : Γ} {Q : Prop}
    (he : tally T i x y = unit Q) (hq : Q) (f : τ → Γ) :
    ∃! z, ∃ t, T t i = x ∧ T t (i+1) = y ∧ f t = z := by
  rw [tally,sum_unit,unit,if_pos hq,Set.ncard_eq_one] at he
  obtain ⟨t,ht⟩ := he
  have hs (u : τ) : (T u i = x ∧ T u (i+1) = y) ↔ u = t :=
    Set.ext_iff.mp ht u
  obtain ⟨hx,hy⟩ := (hs t).mpr rfl
  refine ⟨f t,⟨t,hx,hy,rfl⟩,?_⟩
  rintro _ ⟨u,hu,hv,rfl⟩
  exact congrArg f ((hs u).mp ⟨hu,hv⟩)

omit [Fintype Γ] in
lemma decomp_of_tally (T : τ → Tri Γ)
    (ha : ∀ x y, tally T 0 x y = unit (G.ab x y))
    (hb : ∀ y z, tally T 1 y z = unit (G.bc y z))
    (hc : ∀ z x, tally T 2 z x = unit (G.ca z x)) : G.Decomp := by
  let Q (x y z : Γ) := ∃ t, T t 0 = x ∧ T t 1 = y ∧ T t 2 = z
  refine ⟨Q,?_,?_,?_,?_⟩
  · rintro x y z ⟨t,hx,hy,hz⟩
    exact ⟨tally_hit (ha x y) t hx hy,tally_hit (hb y z) t hy hz,tally_hit (hc z x) t hz hx⟩
  · exact fun x y h ↦ tally_unique (ha x y) h (fun t ↦ T t 2)
  · intro y z h
    obtain ⟨x,⟨t,hy,hz,hx⟩,hu⟩ := tally_unique (hb y z) h (fun t ↦ T t 0)
    exact ⟨x,⟨t,hx,hy,hz⟩,fun _ ⟨u,ha,hb,hc⟩ ↦ hu _ ⟨u,hb,hc,ha⟩⟩
  · intro z x h
    obtain ⟨y,⟨t,hz,hx,hy⟩,hu⟩ := tally_unique (hc z x) h (fun t ↦ T t 1)
    exact ⟨y,⟨t,hx,hy,hz⟩,fun _ ⟨u,ha,hb,hc⟩ ↦ hu _ ⟨u,hc,ha,hb⟩⟩

lemma close {n d K : ℕ} {L₀ : Set (Tri Γ)} {R : Graph Γ Γ Γ}
    (res : Residual n d K L₀ G R P)
    (sq : Square L) (hp : P ⊆ L) (ht : range T ⊆ L)
    (hd : Disjoint P (range T)) (hi : Function.Injective T)
    (ha : ∀ x y, tally N 0 x y = unit (R.ab x y) + tally T 0 x y)
    (hb : ∀ y z, tally N 1 y z = unit (R.bc y z) + tally T 1 y z)
    (hc : ∀ z x, tally N 2 z x = unit (R.ca z x) + tally T 2 z x) : G.Decomp := by
  apply decomp_of_tally (finish L P T N)
  · exact fun x y ↦ finish_count sq hp ht hd hi 0 x y _ _ (res.ab x y) (res.delA x y) (ha x y)
  · exact fun y z ↦ finish_count sq hp ht hd hi 1 y z _ _ (res.bc y z) (res.delB y z) (hb y z)
  · exact fun z x ↦ finish_count sq hp ht hd hi 2 z x _ _ (res.ca z x) (res.delC z x) (hc z x)

end Rota.Triangle.Strip
