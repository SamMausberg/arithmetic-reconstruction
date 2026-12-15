import Arithmetic.Rank.Expansion.RankExpanderDouble

/-!
A reducing linear relation admits a commuting single-valued selection
on its domain. We extend this selection by zero on the orthogonal
complement of that domain. The vertical part costs at most its
dimension in rank.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {U : ι → End ℂ V}

def domain (Y : Submodule ℂ (V × V)) := Y.map (LinearMap.fst ℂ V V)
def vertical (Y : Submodule ℂ (V × V)) := Y.comap (LinearMap.inr ℂ V V)

omit [FiniteDimensional ℂ V] in
lemma vertical_iff {Y : Submodule ℂ (V × V)} {v : V} :
    v ∈ vertical Y ↔ (0,v) ∈ Y := Iff.rfl

omit [FiniteDimensional ℂ V] in
lemma domain_mem {Y : Submodule ℂ (V × V)} {x y : V} (h : (x,y) ∈ Y) :
    x ∈ domain Y := ⟨(x,y),h,rfl⟩

omit [FiniteDimensional ℂ V] in
lemma vertical_sub {Y : Submodule ℂ (V × V)} {x y z : V}
    (hy : (x,y) ∈ Y) (hz : (x,z) ∈ Y) : y-z ∈ vertical Y := by
  rw [vertical_iff]
  simpa using Y.sub_mem hy hz

lemma stable_parts {Y : Submodule ℂ (V × V)} (h : Stable (doubled U) Y) :
    Stable U (domain Y) ∧ Stable U (vertical Y) := by
  constructor
  · rintro i _ ⟨v,hv,rfl⟩
    have hu : (U i v.1,U i v.2) ∈ Y := (h i v hv).1
    have hv' := (h i v hv).2
    rw [doubled,twice_adj] at hv'
    exact ⟨domain_mem hu,domain_mem (show ((U i).adjoint v.1,(U i).adjoint v.2) ∈ Y from hv')⟩
  · intro i v hv
    obtain ⟨h1,h2⟩ := h i (0,v) hv
    rw [doubled,twice_adj] at h2
    change (U i 0,U i v) ∈ Y at h1
    change ((U i).adjoint 0,(U i).adjoint v) ∈ Y at h2
    rw [map_zero] at h1 h2
    exact ⟨h1,h2⟩

theorem select_relation {Y : Submodule ℂ (V × V)} (h : Stable (doubled U) Y) :
    ∃ B : End ℂ V, (∀ i, Commute B (U i)) ∧
    ∀ x, (proj (domain Y) x,B x) ∈ Y := by
  let D := domain Y
  let M := vertical Y
  have hd : Stable U D := (stable_parts h).1
  have hm : Stable U M := (stable_parts h).2
  let f : Y →ₗ[ℂ] D := (LinearMap.fst ℂ V V).submoduleMap Y
  have hf : Function.Surjective f := LinearMap.submoduleMap_surjective _ _
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let L := (LinearMap.snd ℂ V V).comp
    (Y.subtype.comp (g.comp D.orthogonalProjection.toLinearMap))
  have hl : ∀ x, (proj D x,L x) ∈ Y := by
    intro x
    let v := g (D.orthogonalProjection x)
    have he : v.val.1 = proj D x :=
      congrArg Subtype.val (DFunLike.congr_fun hg (D.orthogonalProjection x))
    change (proj D x,v.val.2) ∈ Y
    rw [← he]
    exact v.property
  let B := L - proj M * L
  have hb : ∀ x, (proj D x,B x) ∈ Y := by
    intro x
    have hu : (0,proj M (L x)) ∈ Y := proj_mem M _
    change (proj D x,L x - proj M (L x)) ∈ Y
    simpa using Y.sub_mem (hl x) hu
  have hz : ∀ x, proj M (B x) = 0 := by
    intro x
    change proj M (L x - proj M (L x)) = 0
    rw [map_sub,proj_fix (proj_mem _ _),sub_self]
  refine ⟨B,?_,hb⟩
  intro i
  apply LinearMap.ext
  intro x
  have hy : (U i (proj D x),U i (B x)) ∈ Y := (h i _ (hb x)).1
  have he : proj D (U i x) = U i (proj D x) := DFunLike.congr_fun (hd.central i).1.eq x
  rw [← he] at hy
  have hw : B (U i x) - U i (B x) ∈ M := vertical_sub (hb _) hy
  have hw' := proj_fix hw
  rw [map_sub,hz,show proj M (U i (B x)) = U i (proj M (B x)) from
    DFunLike.congr_fun (hm.central i).1.eq _,hz,map_zero,sub_zero] at hw'
  exact sub_eq_zero.mp hw'.symm

def rk (A : End ℂ V) := finrank ℂ (LinearMap.range A)

omit [FiniteDimensional ℂ V] in
lemma graph_dim (A : End ℂ V) : finrank ℂ A.graph = finrank ℂ V := by
  rw [LinearMap.graph_eq_range_prod]
  apply LinearMap.finrank_range_of_inj
  exact fun _ _ h => congrArg Prod.fst h

lemma submap_rank {M W : Submodule ℂ V} {A : End ℂ V}
    (h : ∀ x ∈ W, A x ∈ M) : finrank ℂ W ≤ finrank ℂ M + finrank ℂ (LinearMap.ker A) := by
  let B := A.comp W.subtype
  have hr : LinearMap.range B ≤ M := by
    rintro _ ⟨x,rfl⟩
    exact h x x.property
  have hk : (LinearMap.ker B).map W.subtype ≤ LinearMap.ker A := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  rw [← B.finrank_range_add_finrank_ker]
  refine Nat.add_le_add (Submodule.finrank_mono hr) ?_
  rw [((LinearMap.ker B).equivMapOfInjective W.subtype W.subtype_injective).finrank_eq]
  exact Submodule.finrank_mono hk

lemma relation_rank {Y : Submodule ℂ (V × V)} {B : End ℂ V}
    (h : ∀ x, (proj (domain Y) x,B x) ∈ Y) (A : End ℂ V) :
    rk (A - B) ≤ distance (V := Double V) A.graph Y := by
  let J := LinearMap.id.prod A
  let W := Y.comap J
  let M := vertical Y
  let R := A.graph ⊓ Y
  let N := M.map (LinearMap.inr ℂ V V)
  have hj : Function.Injective J := fun _ _ h => congrArg Prod.fst h
  have hr : W.map J = R := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨z,hz,he⟩
      rw [← he]
      exact ⟨rfl,hz⟩
    · rintro ⟨hg,hy⟩
      change y = A x at hg
      subst y
      exact ⟨x,hy,rfl⟩
  have hw : finrank ℂ W = finrank ℂ R := by
    rw [← hr]
    exact (W.equivMapOfInjective J hj).finrank_eq
  have hn : finrank ℂ N = finrank ℂ M :=
    (M.equivMapOfInjective (LinearMap.inr ℂ V V) LinearMap.inr_injective).finrank_eq.symm
  have hle : R ⊔ N ≤ Y := sup_le inf_le_right (by rintro _ ⟨x,hx,rfl⟩; exact hx)
  have hdis : R ⊓ N = ⊥ := by
    apply bot_unique
    rintro _ ⟨⟨hg,_⟩,x,_,rfl⟩
    change x = A 0 at hg
    rw [map_zero] at hg
    subst x
    simp
  have hd := Submodule.finrank_sup_add_finrank_inf_eq R N
  rw [hdis,finrank_bot,hn] at hd
  have hsum := Submodule.finrank_mono hle
  have hker : finrank ℂ W ≤ finrank ℂ M + finrank ℂ (LinearMap.ker (A-B)) := by
    apply submap_rank
    intro x hx
    have hy : (x,A x) ∈ Y := hx
    have hb := h x
    rw [proj_fix (domain_mem hy)] at hb
    exact vertical_sub hy hb
  have hk := (A-B).finrank_range_add_finrank_ker
  change finrank ℂ (LinearMap.range (A-B)) ≤ finrank ℂ A.graph + finrank ℂ Y - 2*finrank ℂ R
  rw [graph_dim]
  omega

end RankExpander
