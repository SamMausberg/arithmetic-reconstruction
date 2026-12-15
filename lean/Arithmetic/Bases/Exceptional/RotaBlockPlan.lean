import Arithmetic.Bases.Exceptional.RotaBlockRanks

/-! An instance-specific version of block assembly. The choice of
coordinate split and both label splits may depend on the two known bases. -/
noncomputable section
namespace Rota.Block
open Matrix Set
open scoped Classical
variable {I J K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def Plan (X Y : Sq I K) :=
  ∃ (D : I → Set I) (s t : Equiv.Perm I), Mask D 3 ∧
    ∀ Z : Sq I K, Z.det ≠ 0 → ∃ u : Equiv.Perm I, Test D ![s,t,u] ![X,Y,Z]

theorem Case.plan (h : Case I K twoKnown) {X Y : Sq I K} (hx : X.det ≠ 0) (hy : Y.det ≠ 0) :
    Plan X Y := by
  have hb (Z : Sq I K) (hz : Z.det ≠ 0) (i : Fin 3) :
      (![X,Y,Z] i).det ≠ 0 := by
    fin_cases i
    · exact hx
    · exact hy
    exact hz
  obtain ⟨D,p,hd,hp⟩ := h _ (hb X hx)
  refine ⟨D,p 0,p 1,by simpa only [Fintype.card_fin] using hd,?_⟩
  intro Z hz
  obtain ⟨q,hq,ht⟩ := hp _ (hb Z hz) (by
    intro a ha
    fin_cases a
    · rfl
    · rfl
    exact (ha rfl).elim)
  have heq : ![p 0,p 1,q 2] = q := by
    funext a
    fin_cases a
    · exact (hq 0 (by unfold twoKnown; decide)).symm
    · exact (hq 1 (by unfold twoKnown; decide)).symm
    rfl
  exact ⟨q 2,by rwa [heq]⟩

theorem of_plans (h : ∀ X Y : Sq I K, X.det ≠ 0 → Y.det ≠ 0 → Plan X Y) :
    Case I K twoKnown := by
  apply build
  intro X Y hx hy
  obtain ⟨D,s,t,hd,hp⟩ := h X Y hx hy
  refine ⟨D,s,t,hd,?_⟩
  intro Z hz
  obtain ⟨u,hu⟩ := hp Z hz
  refine ⟨u,?_⟩
  intro i v hv h₀ h₁ h₂
  apply hu i v hv
  intro a
  fin_cases a
  · exact h₀
  · exact h₁
  exact h₂

lemma Plan.move (e : I ≃ J) {X Y : Sq J K}
    (h : Plan (X.submatrix e e) (Y.submatrix e e)) : Plan X Y := by
  classical
  obtain ⟨D,s,t,hd,hp⟩ := h
  refine ⟨moved e D,transport e s,transport e t,hd.moved e,?_⟩
  intro Z hz
  obtain ⟨u,hu⟩ := hp (Z.submatrix e e) (by rwa [det_submatrix_equiv_self])
  refine ⟨transport e u,?_⟩
  have hp' : ![transport e s,transport e t,transport e u] =
      fun a : Fin 3 => transport e (![s,t,u] a) := by funext a; fin_cases a <;> rfl
  rw [hp']
  apply Test.moved e
  have hx' : (fun a : Fin 3 => (![X,Y,Z] a).submatrix e e) =
      ![X.submatrix e e,Y.submatrix e e,Z.submatrix e e] := by funext a; fin_cases a <;> rfl
  rwa [hx']

lemma Plan.join {X Y : Sq (I ⊕ J) K} {p q : Equiv.Perm (I ⊕ J)}
    (h : Plan (lo X p) (lo Y q)) (g : Plan (hi X p) (hi Y q)) : Plan X Y := by
  obtain ⟨D,s,t,hd,hp⟩ := h
  obtain ⟨F,s',t',hf,hq⟩ := g
  refine ⟨_,(Equiv.sumCongr s s').trans p,(Equiv.sumCongr t t').trans q,hd.joined hf,?_⟩
  intro Z hz
  obtain ⟨r,hr,hr'⟩ := complementary Z hz
  obtain ⟨u,hu⟩ := hp _ hr
  obtain ⟨u',hu'⟩ := hq _ hr'
  refine ⟨(Equiv.sumCongr u u').trans r,?_⟩
  have he : ![(Equiv.sumCongr s s').trans p,(Equiv.sumCongr t t').trans q,
        (Equiv.sumCongr u u').trans r] = combine ![p,q,r] ![s,t,u] ![s',t',u'] := by
    funext a; fin_cases a <;> rfl
  rw [he]
  apply join_test
  · have he' : (fun a : Fin 3 => lo (![X,Y,Z] a) (![p,q,r] a)) =
        ![lo X p,lo Y q,lo Z r] := by funext a; fin_cases a <;> rfl
    rwa [he']
  have he' : (fun a : Fin 3 => hi (![X,Y,Z] a) (![p,q,r] a)) =
      ![hi X p,hi Y q,hi Z r] := by funext a; fin_cases a <;> rfl
  rwa [he']

end Rota.Block
