import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Order

/-!
Minimizing the defect of three subspaces. The presentation at the first
label uses the numerator A ∩ (B + C) and denominator (A ∩ B) + (A ∩ C).
A maximal minimizer kills the original defect whenever the upper triple
does. This uses no spanning or common-intersection hypotheses.
-/
noncomputable section
namespace TripleDefect
open Module Submodule

structure Triple (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  A : Submodule K V
  B : Submodule K V
  C : Submodule K V

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

structure Below (L Y : Triple K V) : Prop where
  a : L.A ≤ Y.A
  b : L.B ≤ Y.B
  c : L.C ≤ Y.C

structure Between (L U Y : Triple K V) : Prop where
  lo : Below L Y
  hi : Below Y U

def num (Y : Triple K V) := Y.A ⊓ (Y.B ⊔ Y.C)
def den (Y : Triple K V) := (Y.A ⊓ Y.B) ⊔ (Y.A ⊓ Y.C)
def defect (Y : Triple K V) := finrank K (num Y) - finrank K (den Y)
def size (Y : Triple K V) := finrank K Y.A + finrank K Y.B + finrank K Y.C
def Kills (L U : Triple K V) := num L ≤ den U

variable {L U Y Z : Triple K V}

theorem den_le (Y : Triple K V) : den Y ≤ num Y := by
  unfold den num
  order

theorem den_mono (h : Below Y Z) : den Y ≤ den Z :=
  sup_le_sup (inf_le_inf h.a h.b) (inf_le_inf h.a h.c)

theorem num_mono (h : Below Y Z) : num Y ≤ num Z :=
  inf_le_inf h.a (sup_le_sup h.b h.c)

variable [FiniteDimensional K V]

theorem gain (A B S : Submodule K V) (h : A ≤ B) :
    finrank K (B ⊔ S : Submodule K V) + finrank K A ≤ finrank K (A ⊔ S : Submodule K V) + finrank K B := by
  have := finrank_mono (inf_le_inf_right S h)
  have := finrank_sup_add_finrank_inf_eq A S
  have := finrank_sup_add_finrank_inf_eq B S
  omega

theorem image_size (f : V →ₗ[K] W) (A : Submodule K V) :
    finrank K (A.map f) + finrank K (LinearMap.ker f) =
      finrank K (A ⊔ LinearMap.ker f : Submodule K V) := by
  have h := (f.domRestrict (A ⊔ LinearMap.ker f)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.map_sup,
    (LinearMap.le_ker_iff_map (f:=f)).mp (le_refl _),sup_bot_eq] at h
  have e := (submoduleOfEquivOfLe
    (show LinearMap.ker f ≤ A ⊔ LinearMap.ker f from le_sup_right)).finrank_eq
  rw [← e]
  exact h

/-- Simultaneous enlargement along the three edges of a split relation.
The first numerator gains at most one dimension beyond the increase in A.
The first denominator gains at least one beyond that increase. -/
theorem enlarge (h : Between L U Y) (hu : Kills L U) (hy : ¬ Kills L Y) :
    ∃ Z, Between L U Z ∧ defect Z ≤ defect Y ∧ size Y < size Z := by
  classical
  obtain ⟨x,hx,hxy⟩ := Set.not_subset.mp (show ¬ (num L : Set V) ⊆ den Y from hy)
  obtain ⟨a,ha,b,hb,hab⟩ := mem_sup.mp (hu hx)

  let R : Submodule K V := span K {a}
  let S : Submodule K V := span K {b}
  let T : Submodule K V := span K {x}
  let Z : Triple K V := ⟨Y.A ⊔ R,Y.B ⊔ R,Y.C ⊔ S⟩
  have yz : Below Y Z := ⟨le_sup_left,le_sup_left,le_sup_left⟩
  have zu : Below Z U :=
    ⟨sup_le h.hi.a ((span_singleton_le_iff_mem _ _).mpr ha.1),
     sup_le h.hi.b ((span_singleton_le_iff_mem _ _).mpr ha.2),
     sup_le h.hi.c ((span_singleton_le_iff_mem _ _).mpr hb.2)⟩
  have hz : Between L U Z :=
    ⟨⟨h.lo.a.trans yz.a,h.lo.b.trans yz.b,h.lo.c.trans yz.c⟩,zu⟩
  have ra : R ≤ Z.A := le_sup_right
  have rb : R ≤ Z.B := le_sup_right
  have sc : S ≤ Z.C := le_sup_right
  have ar : a ∈ R := subset_span (Set.mem_singleton a)
  have bs : b ∈ S := subset_span (Set.mem_singleton b)
  have xa : x ∈ Y.A := h.lo.a hx.1
  have xb : x ∈ Y.B ⊔ Y.C := sup_le_sup h.lo.b h.lo.c hx.2
  have ba : b ∈ Z.A := by
    have hm := Z.A.sub_mem (yz.a xa) (ra ar)
    rwa [←hab,add_sub_cancel_left] at hm
  have xd : x ∈ den Z := mem_sup.mpr ⟨a,⟨ra ar,rb ar⟩,b,⟨ba,sc bs⟩,hab⟩
  have denZ : (den Y ⊔ T) ⊔ R ≤ den Z :=
    sup_le (sup_le (den_mono yz) ((span_singleton_le_iff_mem _ _).mpr xd))
      ((le_inf ra rb).trans le_sup_left)
  have dt : den Y ⊔ T ≤ Y.A := sup_le ((den_le Y).trans inf_le_left)
    ((span_singleton_le_iff_mem _ _).mpr xa)
  have dx : finrank K (den Y) < finrank K (den Y ⊔ T : Submodule K V) := by
    apply finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge le_sup_left ?_
    intro h'
    exact hxy (h' (mem_sup_right (show x ∈ T from subset_span (Set.mem_singleton x))))
  have too := gain _ _ R dt
  have dl := finrank_mono denZ
  have df : finrank K (den Y) + finrank K Z.A <
      finrank K (den Z) + finrank K Y.A := by
    change finrank K (den Y) + finrank K (Y.A ⊔ R : Submodule K V) < _
    omega
  have bct : Z.B ⊔ Z.C ≤ (Y.B ⊔ Y.C) ⊔ R := by
    have br : b ∈ (Y.B ⊔ Y.C) ⊔ R := by
      have hm := ((Y.B ⊔ Y.C) ⊔ R).sub_mem (mem_sup_left xb) (mem_sup_right ar)
      rwa [←hab,add_sub_cancel_left] at hm
    exact sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      (sup_le (le_sup_right.trans le_sup_left) ((span_singleton_le_iff_mem _ _).mpr br))
  have cr : finrank K R ≤ 1 := by
    by_cases e : a = 0
    · unfold R; rw [span_singleton_eq_bot.mpr e]; simp
    · exact (finrank_span_singleton e).le
  have bc : finrank K (Z.B ⊔ Z.C : Submodule K V) ≤ finrank K (Y.B ⊔ Y.C : Submodule K V) + 1 := by
    have := finrank_mono bct
    have := finrank_sup_add_finrank_inf_eq (Y.B ⊔ Y.C) R
    omega
  have ns := finrank_mono (sup_le_sup yz.a (sup_le_sup yz.b yz.c))
  have nu := finrank_sup_add_finrank_inf_eq Y.A (Y.B ⊔ Y.C)
  have nv := finrank_sup_add_finrank_inf_eq Z.A (Z.B ⊔ Z.C)
  have mn := finrank_mono (den_le Y)
  have de : defect Z ≤ defect Y := by unfold defect num at ⊢ mn; omega
  have gy : size Y < size Z := by
    have ma := finrank_mono yz.a
    have mb := finrank_mono yz.b
    have mc := finrank_mono yz.c
    by_contra he
    unfold size at he
    have eq : Below Z Y :=
      ⟨(eq_of_le_of_finrank_le yz.a (by omega)).ge,
       (eq_of_le_of_finrank_le yz.b (by omega)).ge,
       (eq_of_le_of_finrank_le yz.c (by omega)).ge⟩
    exact hxy (den_mono eq xd)
  exact ⟨Z,hz,de,gy⟩

/-- Among the triples minimizing the defect choose one of maximum total
dimension. It then kills all relations from the lower triple. -/
theorem minimizing (h : Below L U) (hu : Kills L U) :
    ∃ Y, Between L U Y ∧ Kills L Y ∧ ∀ Z, Between L U Z → defect Y ≤ defect Z := by
  classical
  have existsD : ∃ d, ∃ Y, Between L U Y ∧ defect Y = d :=
    ⟨defect L,L,⟨⟨le_rfl,le_rfl,le_rfl⟩,h⟩,rfl⟩
  let d := Nat.find existsD
  have existsS : ∃ s, ∃ Y, Between L U Y ∧ defect Y = d ∧ size U - size Y = s := by
    obtain ⟨Y,hy,hd⟩ := Nat.find_spec existsD
    exact ⟨_,Y,hy,hd,rfl⟩
  obtain ⟨Y,hy,hd,hs⟩ := Nat.find_spec existsS
  have best (Z : Triple K V) (hz : Between L U Z) : defect Y ≤ defect Z :=
    hd.le.trans (Nat.find_min' existsD ⟨Z,hz,rfl⟩)
  refine ⟨Y,hy,?_,best⟩
  by_contra hn
  obtain ⟨Z,hz,hzle,hgt⟩ := enlarge hy hu hn
  have he : defect Z = d := le_antisymm (hzle.trans hd.le) (hd.ge.trans (best Z hz))
  have hs' := Nat.find_min' existsS (m := size U - size Z) ⟨Z,hz,he,rfl⟩
  have hzu : size Z ≤ size U := by
    unfold size
    exact Nat.add_le_add (Nat.add_le_add (finrank_mono hz.hi.a) (finrank_mono hz.hi.b))
      (finrank_mono hz.hi.c)
  omega

def image (f : V →ₗ[K] W) (Y : Triple K V) : Triple K W :=
  ⟨Y.A.map f,Y.B.map f,Y.C.map f⟩

/-- Defect created by a quotient cannot exceed the dimension of its kernel
when the source triple is distributive. -/
theorem image_bound [FiniteDimensional K W] (f : V →ₗ[K] W)
    (hy : Kills Y Y) : defect (image f Y) ≤ finrank K (LinearMap.ker f) := by
  let X := Y.B ⊔ Y.C
  let N := LinearMap.ker f
  have he : (Y.A ⊓ X : Submodule K V).map f ≤ den (image f Y) := by
    change (num Y).map f ≤ _
    refine (map_mono hy).trans ?_
    unfold den
    rw [Submodule.map_sup]
    exact sup_le_sup (map_inf_le f) (map_inf_le f)
  have de := finrank_mono he
  have dh := gain (Y.A ⊓ X) Y.A N inf_le_left
  have ds := finrank_sup_add_finrank_inf_eq X N
  have dn := finrank_mono (show Y.A ⊔ X ≤ (Y.A ⊔ X) ⊔ N from le_sup_left)
  have DA := image_size f Y.A
  have DX := image_size f X
  have DI := image_size f (Y.A ⊓ X)
  have DU := image_size f (Y.A ⊔ X)
  rw [Submodule.map_sup] at DU
  have EA := finrank_sup_add_finrank_inf_eq Y.A X
  have EB := finrank_sup_add_finrank_inf_eq (Y.A.map f) (X.map f)
  have en : num (image f Y) = Y.A.map f ⊓ X.map f := by
    unfold num image X
    rw [Submodule.map_sup]
  unfold defect
  rw [en]
  unfold N at dh ds dn
  omega

end TripleDefect
