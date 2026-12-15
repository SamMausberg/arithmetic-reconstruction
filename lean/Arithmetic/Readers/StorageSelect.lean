import Arithmetic.Readers.StorageAdaptive
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Selecting linear forms over an arbitrary field.
A bank of forms serves a reader if those vanishing on the reader's
kernel distinguish its cosets. The reader can extract a fixed list
whose length is bounded by its demand.
-/
noncomputable section
open scoped Classical
open Module
namespace ExactStorage

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev Bank (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  Finset (V →ₗ[K] K)

def ReadAt (S : Bank K V) (A : Submodule K V) (x : V) : Prop :=
  ∀ f ∈ S, A ≤ LinearMap.ker f → f x = 0

def Detect (S : Bank K V) (G L : Submodule K V) : Prop :=
  ∀ x ∈ G, ReadAt S L x → x ∈ L

def toStore (S : Bank K V) (x : V) (f : ↥S) : K := f.val x

def HasFixed (S : Bank K V) (A : Submodule K V) : Prop :=
  ∃ u : Fin (demand A) → Option ↥S, Adaptive A (toStore S) (fun _ => u)

variable {S T : Bank K V} {A B G L : Submodule K V}

lemma ReadAt.shrink {x : V} (h : ReadAt T A x) (h' : S ⊆ T) : ReadAt S A x :=
  fun f hf => h f (h' hf)

lemma ReadAt.weaken {x : V} (h : ReadAt S A x) (h' : A ≤ B) : ReadAt S B x :=
  fun f hf hB => h f hf (h'.trans hB)

lemma ReadAt.sub {x a : V} (h : ReadAt S A x) (h' : a ∈ A) : ReadAt S A (x-a) := by
  intro f hf hA
  have z : f a = 0 := hA h'
  rw [map_sub, z, sub_zero]
  exact h f hf hA

lemma Detect.mono (h : Detect S G L) (h' : S ⊆ T) : Detect T G L :=
  fun x hx hr => h x hx (hr.shrink h')

variable [FiniteDimensional K V]

/-- A greedy extraction within an arbitrary class of admissible forms. -/
lemma extract_forms (P : (V →ₗ[K] K) → Prop) (incl : L ≤ G)
    (many : ∀ x ∈ G, x ∉ L → ∃ f : V →ₗ[K] K, P f ∧ L ≤ LinearMap.ker f ∧ f x ≠ 0)
    (n : ℕ) (rank : finrank K G ≤ n) :
    ∃ S : Bank K V, S.card + finrank K L ≤ finrank K G ∧
      (∀ f ∈ S, P f ∧ L ≤ LinearMap.ker f) ∧
      ∀ x ∈ G, (∀ f ∈ S, f x = 0) → x ∈ L := by
  induction n generalizing G with
  | zero =>
    have k := Submodule.finrank_mono incl
    have h := Submodule.eq_of_le_of_finrank_eq incl (by omega)
    exact ⟨∅, by simpa using k, by simp, fun x hx _ => h.symm ▸ hx⟩
  | succ n ih =>
    by_cases e : G ≤ L
    · exact ⟨∅, by simpa using Submodule.finrank_mono incl, by simp, fun _ hx _ => e hx⟩
    obtain ⟨x,hx,hne⟩ := SetLike.not_le_iff_exists.mp e
    obtain ⟨f,pf,van,sep⟩ := many x hx hne
    let D := G ⊓ LinearMap.ker f
    have hlt : D < G :=
      lt_of_le_not_ge inf_le_left (fun h => sep ((h hx).2))
    have rlt := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨U,cu,all,det⟩ := ih (G:=D) (le_inf incl van)
      (fun y hy => many y hy.1) (by omega)
    refine ⟨insert f U, ?_, ?_, ?_⟩
    · have k := Finset.card_insert_le f U
      omega
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hu
      · exact ⟨pf,van⟩
      · exact all g hu
    · intro y hy r
      exact det y ⟨hy, r f (Finset.mem_insert_self _ _)⟩
        (fun g hg => r g (Finset.mem_insert_of_mem hg))

lemma exists_bank (h : L ≤ G) :
    ∃ S : Bank K V, (S.card : ℝ) ≤ rd G - rd L ∧ Detect S G L := by
  have enough : ∀ x ∈ G, x ∉ L →
      ∃ f : V →ₗ[K] K, True ∧ L ≤ LinearMap.ker f ∧ f x ≠ 0 := by
    intro x _ hx
    obtain ⟨f,hf,hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    refine ⟨f,trivial,?_,hf⟩
    intro y hy
    have a : f y ∈ L.map f := ⟨y,hy,rfl⟩
    rw [hf'] at a
    exact a
  obtain ⟨S,cs,all,det⟩ := extract_forms (fun _ => True) h enough _ le_rfl
  refine ⟨S, ?_, fun x hx r => det x hx (fun f hf => r f hf (all f hf).2)⟩
  rw [le_sub_iff_add_le,rd,rd]
  exact_mod_cast cs

omit [FiniteDimensional K V] in
lemma finite_list {n : ℕ} (sub : T ⊆ S) (size : T.card ≤ n) :
    ∃ t : Fin n → Option ↥S, ∀ f ∈ T, ∃ i c, t i = some c ∧ c.val = f := by
  let e : ↥T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
  refine ⟨fun i => if h : i.val < T.card then
      some ⟨(e.symm ⟨i.val,h⟩).val,sub (e.symm ⟨i.val,h⟩).property⟩ else none,?_⟩
  intro f hf
  let j := e ⟨f,hf⟩
  refine ⟨Fin.castLE size j,⟨f,sub hf⟩,?_,rfl⟩
  dsimp only
  rw [dif_pos (show (Fin.castLE size j).val < T.card from j.isLt)]
  apply congrArg some
  apply Subtype.ext
  exact congrArg (fun u : ↥T => u.val) (e.symm_apply_apply ⟨f,hf⟩)

theorem Detect.fixed (h : Detect S ⊤ A) : HasFixed S A := by
  have enough : ∀ x ∈ (⊤ : Submodule K V), x ∉ A →
      ∃ f : V →ₗ[K] K, f ∈ S ∧ A ≤ LinearMap.ker f ∧ f x ≠ 0 := by
    intro x hx hn
    by_contra e
    exact hn (h x hx (fun f hf hv => by
      by_contra hf'
      exact e ⟨f,hf,hv,hf'⟩))
  obtain ⟨T,ct,all,det⟩ := extract_forms (fun f => f ∈ S) le_top enough _ le_rfl
  rw [finrank_top] at ct
  obtain ⟨t,cover⟩ := finite_list (S:=S) (T:=T) (n:=demand A)
    (fun f hf => (all f hf).1) (by unfold demand; omega)
  refine ⟨t, fun _ _ _ _ => rfl, ?_⟩
  intro x y he
  apply det (x-y) (Submodule.mem_top)
  intro f hf
  obtain ⟨i,c,hc,rfl⟩ := cover f hf
  have hi := he i
  simp only [reply,hc,Option.map_some,Option.some.injEq,toStore] at hi
  rw [map_sub, sub_eq_zero]
  exact hi

end ExactStorage
end
