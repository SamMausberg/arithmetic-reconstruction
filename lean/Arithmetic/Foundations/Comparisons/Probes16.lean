import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Recovering the unoriented graph from improving swaps

Over a field of two elements take any invertible linear transformation.
Retain only the set of pairs (u,v) with v(u)=0 for which replacing
the identity by x ↦ x + v(x)u decreases rank distance. These bits
determine the transformation up to inversion, in every finite dimension.
The initial rank is not part of the data. Inclusion among the sets of
improving moves recovers absolute order up to the same ambiguity.
-/

namespace Probes16

open Module LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [FiniteDimensional F V]

/-- A strict rank decrease at a rank-one update. -/
def Drop (A : V →ₗ[F] V) (u : V) (v : V →ₗ[F] F) : Prop :=
  finrank F (range (A - v.smulRight u)) < finrank F (range A)

variable (bit : ∀ a : F, a = 0 ∨ a = 1)
include bit

omit [FiniteDimensional F V] in
private lemma twice (x : V) : x + x = 0 := by
  have h : (1:F) + 1 = 0 := by
    rcases bit (1+1) with h | h
    · exact h
    · exact (one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))).elim
  simpa [add_smul] using congrArg (fun a : F => a • x) h

/-- A rank decrease requires a nonempty fibre on which the form is one. -/
theorem drop_iff (A : V →ₗ[F] V) (u : V) (v : V →ₗ[F] F) :
    Drop A u v ↔ u ∈ range A ∧ ∀ x, A x = u → v x = 1 := by
  let B := A - v.smulRight u
  have a := finrank_range_add_finrank_ker A
  have b := finrank_range_add_finrank_ker B
  change finrank F (range B) < finrank F (range A) ↔ _
  constructor
  · intro h
    have bad : ¬ker B ≤ ker A := fun h' => by
      have := Submodule.finrank_mono h'
      omega
    constructor
    · by_contra hn
      apply bad
      intro x hx
      have eq : A x = v x • u := sub_eq_zero.mp (mem_ker.mp hx)
      rcases bit (v x) with hh | hh
      · exact mem_ker.mpr (by simpa [hh] using eq)
      · exact (hn ⟨x,by simpa [hh] using eq⟩).elim
    · intro x hx
      rcases bit (v x) with hh | hh
      · have sub : range A ≤ range B := by
          rintro _ ⟨y,rfl⟩
          have xu : u ∈ range B := ⟨x,by simp [B,hx,hh]⟩
          have by' : B y ∈ range B := ⟨y,rfl⟩
          have hsum := (range B).add_mem by' ((range B).smul_mem (v y) xu)
          simpa [B] using hsum
        exact (not_le.mpr h (Submodule.finrank_mono sub)).elim
      · exact hh
  · rintro ⟨⟨x,hx⟩,hall⟩
    have vx := hall x hx
    have u0 : u ≠ 0 := by
      intro h
      have q := hall 0 (by simp [h])
      simp at q
    have sub : ker A ≤ ker B := by
      intro z hz
      have az := mem_ker.mp hz
      have eq := hall (x+z) (by simp [hx,az])
      rw [map_add, vx] at eq
      have vz : v z = 0 := add_left_cancel (eq.trans (add_zero _).symm)
      exact mem_ker.mpr (by simp [B,az,vz])
    have strict : ker A < ker B := lt_of_le_not_ge sub (by
      intro back
      have hx' : x ∈ ker B := mem_ker.mpr (by simp [B,hx,vx])
      exact u0 (hx.symm.trans (mem_ker.mp (back hx'))))
    have := Submodule.finrank_lt_finrank_of_lt strict
    omega

variable (G H : V ≃ₗ[F] V)

omit bit in
/-- The displacement relative to the identity. -/
def delta (g : V ≃ₗ[F] V) : V →ₗ[F] V := g.toLinearMap - LinearMap.id

omit bit in
/-- Exactly one bit per transvection, with the identity contributing no bit. -/
def improves (g : V ≃ₗ[F] V) (u : V) (v : V →ₗ[F] F) : Prop :=
  v u = 0 ∧ Drop (delta g) u v

omit [FiniteDimensional F V] in
private lemma self_ne (u : V) (hu : u ≠ 0) : delta G u ≠ u := by
  intro h
  have q : G u = u + u := sub_eq_iff_eq_add.mp h
  exact hu (G.injective (q.trans ((twice bit u).trans (map_zero G).symm)))

/-- A separating functional yields an improving swap whose form kills x. -/
lemma separate (u x : V) (hu : u ∈ range (delta G)) (hn : u ≠ 0)
    (h1 : delta G x ≠ u) (h2 : delta G (x+u) ≠ u) :
    ∃ v : V →ₗ[F] F, improves G u v ∧ v x = 0 := by
  let p := Submodule.span F ({delta G x,delta G u} : Set V)
  have bad : u ∉ p := by
    intro h
    obtain ⟨a,b,eq⟩ := Submodule.mem_span_pair.mp h
    rcases bit a with a0|a1 <;> rcases bit b with b0|b1
    · exact hn (by simpa [a0,b0] using eq.symm)
    · exact self_ne bit G u hn (by simpa [a0,b1] using eq)
    · exact h1 (by simpa [a1,b0] using eq)
    · exact h2 (by simpa [a1,b1,map_add] using eq)
  obtain ⟨f,hf,hp⟩ := Submodule.exists_le_ker_of_notMem bad
  have fx : f (delta G x) = 0 := mem_ker.mp (hp (Submodule.subset_span (by simp)))
  have fu : f (delta G u) = 0 := mem_ker.mp (hp (Submodule.subset_span (by simp)))
  have one : f u = 1 := (bit _).resolve_left hf
  refine ⟨f.comp (delta G), ⟨fu,(drop_iff bit _ _ _).mpr ⟨hu,?_⟩⟩,fx⟩
  intro y hy
  simp [hy,one]

theorem edge (same : ∀ u v, improves G u v ↔ improves H u v)
    (x : V) (hx : G x ≠ x) : H x = G x ∨ H (G x) = x := by
  let u := delta G x
  have hn : u ≠ 0 := sub_ne_zero.mpr hx
  have gx : x + u = G x := by
    change x + (G x - x) = G x
    abel
  obtain ⟨v,hv,_⟩ := separate bit G u 0 ⟨x,rfl⟩ hn
    (by simp [hn.symm]) (by simpa using self_ne bit G u hn)
  have hu := ((drop_iff bit _ _ _).mp ((same u v).mp hv).2).1
  by_cases h1 : delta H x = u
  · left
    have eq : H x = u + x := sub_eq_iff_eq_add.mp h1
    exact eq.trans ((add_comm _ _).trans gx)
  by_cases h2 : delta H (x+u) = u
  · right
    rw [← gx]
    have q : H (x+u) = u + (x+u) := sub_eq_iff_eq_add.mp h2
    rw [q,add_left_comm,twice bit,add_zero]
  obtain ⟨w,hw,hwx⟩ := separate bit H u x hu hn h1 h2
  have hit := ((drop_iff bit _ _ _).mp ((same u w).mpr hw).2).2 x rfl
  exact (zero_ne_one (hwx.symm.trans hit)).elim

theorem recover (same : ∀ u v, improves G u v ↔ improves H u v) :
    H = G ∨ H = G.symm := by
  have point : ∀ x, H x = G x ∨ H x = G.symm x := by
    intro x
    by_cases h : H x = x
    · left
      by_contra bad
      have hx : G x ≠ x := fun eq => bad (h.trans eq.symm)
      rcases edge bit G H same x hx with h1|h2
      · exact bad h1
      · exact hx (H.injective (h2.trans h.symm))
    rcases edge bit H G (fun u v => (same u v).symm) x h with h1|h2
    · exact Or.inl h1.symm
    · exact Or.inr (G.injective (h2.trans (G.apply_symm_apply x).symm))
  by_cases eq : H = G
  · exact Or.inl eq
  right
  have hx : ∃ x, H x ≠ G x := by
    by_contra! h
    exact eq (LinearEquiv.ext h)
  obtain ⟨x,hx⟩ := hx
  have hxs := (point x).resolve_left hx
  apply LinearEquiv.ext
  intro y
  by_contra hy
  have hyg := (point y).resolve_right hy
  rcases point (x+y) with h|h
  · rw [map_add,map_add,hyg] at h
    exact hx (add_right_cancel h)
  · rw [map_add,map_add,hxs] at h
    exact hy (add_left_cancel h)


omit [FiniteDimensional F V] in
private lemma interchange (x : V) : delta G.symm (G x) = delta G x := by
  change G.symm (G x) - G x = G x - x
  rw [G.symm_apply_apply, ← neg_sub (G x) x]
  exact neg_eq_of_add_eq_zero_left (twice bit _)

lemma improving_inverse {u : V} {v : V →ₗ[F] F} (h : improves G u v) :
    improves G.symm u v := by
  obtain ⟨hv,hd⟩ := h
  obtain ⟨⟨x,hx⟩,hall⟩ := (drop_iff bit _ _ _).mp hd
  refine ⟨hv,(drop_iff bit _ _ _).mpr ⟨⟨G x,(interchange bit G x).trans hx⟩,?_⟩⟩
  intro z hz
  have hpre : delta G (G.symm z) = u := by
    rw [← interchange bit G (G.symm z), G.apply_symm_apply, hz]
  have eq : z - G.symm z = u := by
    change G (G.symm z) - G.symm z = u at hpre
    rwa [G.apply_symm_apply] at hpre
  have t := congrArg v eq
  rw [map_sub,hv,sub_eq_zero] at t
  exact t.trans (hall _ hpre)

/-- All one-bit responses agree exactly for the two possible orientations. -/
theorem exactly :
    (∀ u v, improves G u v ↔ improves H u v) ↔ H = G ∨ H = G.symm := by
  refine ⟨recover bit G H,?_⟩
  rintro (h|h) u v
  · rw [h]
  · rw [h]
    exact ⟨improving_inverse bit G,fun a => by simpa using improving_inverse bit G.symm a⟩


/-- Absolute order, expressed by additivity of rank distances. -/
def before (g h : V ≃ₗ[F] V) : Prop :=
  finrank F (range (delta g)) + finrank F (range (delta h - delta g)) =
    finrank F (range (delta h))

omit bit in
private lemma by_agreement
    (sub : range (delta G) ≤ range (delta H))
    (h : ∀ x, delta H x ∈ range (delta G) → G x = H x) : before G H := by
  let A := delta G
  let B := delta H
  have dis : range A ⊓ range (B-A) = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨h1,⟨x,rfl⟩⟩
    have hb : B x ∈ range A := by
      simpa using (range A).add_mem h1 (mem_range_self A x)
    have hax : A x = B x := by
      change G x - x = H x - x
      rw [h x hb]
    rw [Submodule.mem_bot,sub_apply,hax,sub_self]
  have joined : range A ⊔ range (B-A) = range B := by
    apply le_antisymm
    · apply sup_le sub
      rintro _ ⟨x,rfl⟩
      exact (range B).sub_mem (mem_range_self B x) (sub (mem_range_self A x))
    · simpa using range_add_le A (B-A)
  have m := (range A).finrank_sup_add_finrank_inf_eq (range (B-A))
  rw [dis,joined] at m
  simpa [before,A,B] using m.symm

omit bit in
lemma improving_mono (h : before G H) (u : V) (v : V →ₗ[F] F)
    (yes : improves G u v) : improves H u v := by
  have a := Submodule.finrank_mono (range_add_le (delta G - v.smulRight u)
    (delta H - delta G))
  rw [show delta G - v.smulRight u + (delta H - delta G) =
    delta H - v.smulRight u by abel] at a
  have b := (range (delta G - v.smulRight u)).finrank_add_le_finrank_add_finrank
    (range (delta H - delta G))
  obtain ⟨hv,hd⟩ := yes
  refine ⟨hv,?_⟩
  unfold before at h
  unfold Drop at hd ⊢
  omega

private lemma in_range (inc : ∀ u v, improves G u v → improves H u v) :
    range (delta G) ≤ range (delta H) := by
  intro u hu
  by_cases hn : u = 0
  · exact hn.symm ▸ (range (delta H)).zero_mem
  obtain ⟨v,hv,_⟩ := separate bit G u 0 hu hn
    (by simp [Ne.symm hn]) (by simpa using self_ne bit G u hn)
  exact ((drop_iff bit _ _ _).mp (inc u v hv).2).1

/-- Every improving move for G also improves H precisely when one
orientation of G precedes H. -/
theorem order_from_swaps :
    (∀ u v, improves G u v → improves H u v) ↔ before G H ∨ before G.symm H := by
  constructor
  · intro inc
    have sub := in_range bit G H inc
    have fibre : ∀ (u x : V), u ∈ range (delta G) → u ≠ 0 → delta H x = u →
        delta G x = u ∨ delta G (x+u) = u := by
      intro u x hu hn hx
      by_contra! bad
      obtain ⟨v,hv,hxv⟩ := separate bit G u x hu hn bad.1 bad.2
      have hit := ((drop_iff bit _ _ _).mp (inc u v hv).2).2 x hx
      exact zero_ne_one (hxv.symm.trans hit)
    have fixed : ∀ w, delta H w = 0 → delta G w = 0 := by
      intro w hw
      by_contra hn
      let u := delta G w
      have hu : u ∈ range (delta G) := ⟨w,rfl⟩
      obtain ⟨y,hy⟩ := sub hu
      have choose := fibre u y hu hn hy
      have choose' := fibre u (y+w) hu hn (by rw [map_add,hy,hw,add_zero])
      have hw' : delta G w = u := rfl
      rw [map_add] at choose
      rw [map_add,map_add,map_add,hw'] at choose'
      rcases choose with a|a <;> rcases choose' with b|b
      · rw [a,twice bit] at b
        exact hn b.symm
      · rw [a,twice bit, zero_add] at b
        exact self_ne bit G u hn b
      · have q := add_right_cancel (b.trans (zero_add u).symm)
        rw [q,zero_add] at a
        exact self_ne bit G u hn a
      · rw [add_right_comm, a, twice bit] at b
        exact hn b.symm
    let L := (range (delta G)).comap (delta H)
    have agree : ∀ x ∈ L, G x = H x ∨ G.symm x = H x := by
      intro x hx
      by_cases hn : delta H x = 0
      · exact Or.inl ((sub_eq_zero.mp (fixed x hn)).trans (sub_eq_zero.mp hn).symm)
      have plus : x + delta H x = H x := by
        change x + (H x - x) = H x
        abel
      rcases fibre _ x hx hn rfl with a|a
      · left
        have aa : G x = delta H x + x := sub_eq_iff_eq_add.mp a
        exact aa.trans ((add_comm _ _).trans plus)
      · right
        rw [plus] at a
        have q : G (H x) = delta H x + H x := sub_eq_iff_eq_add.mp a
        rw [← plus,add_left_comm,twice bit,add_zero] at q
        rw [plus] at q
        exact G.symm_apply_eq.mpr q.symm
    by_cases all : ∀ x ∈ L, G x = H x
    · exact Or.inl (by_agreement G H sub all)
    push_neg at all
    obtain ⟨x,hx,hne⟩ := all
    have ax' := (agree x hx).resolve_left hne
    have sub' : range (delta G.symm) = range (delta G) := by
      ext y
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨G.symm t,by rw [← interchange bit G (G.symm t), G.apply_symm_apply]⟩
      · rintro ⟨t,rfl⟩
        exact ⟨G t,interchange bit G t⟩
    right
    apply by_agreement G.symm H (by rwa [sub'])
    rw [sub']
    intro y hy
    by_contra bad
    have ay := (agree y hy).resolve_right bad
    rcases agree (x+y) (L.add_mem hx hy) with t|t
    · rw [map_add,map_add,ay] at t
      exact hne (add_right_cancel t)
    · rw [map_add,map_add,ax'] at t
      exact bad (add_left_cancel t)
  · rintro (h|h) u v yes
    · exact improving_mono G H h u v yes
    · exact improving_mono G.symm H h u v (improving_inverse bit G yes)

end Probes16
