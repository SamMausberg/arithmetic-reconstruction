import Arithmetic.Rank.Rational.KneserMass
import Arithmetic.Rank.Rational.KneserGlue

/-!
# Recovering a representation in lower dimension from common inputs

The row map for a shared symbol uses an actual pair of m-sets common
to every layer containing that symbol. The identified column spaces
on the cut agree, even if the individual projections do not commute.
-/
namespace RankGap.Kneser.Lift
open Module Finset Transfer Graph922
noncomputable section
open scoped Classical
variable {K W α : Type*} [Field K] [AddCommGroup W] [Module K W]
    [DecidableEq α] {m f n c : ℕ} {G : SimpleGraph α}
    {P : Finset (Token α f) → End K W} {X : End K W}

def small (f : ℕ) (x : α) := insert (core x) (ground α f)

def probe (m : ℕ) (P : Finset (Token α f) → End K W) (x : α) :=
  atom (small f x) m P (core x)

def colPiece (m : ℕ) (P : Finset (Token α f) → End K W) (X : End K W) (x : α) :=
  probe m P x * X

variable (T : ∀ i j, valid G i j → Slice (bag f i j) m (m*n) P X)
include T

theorem probe_pair {x i j : α} (hij : valid G i j) (hx : core x ∈ bag f i j) :
    ∃ A B, Good (bag f i j) m A ∧ Good (bag f i j) m B ∧
      A ∩ B = {core x} ∧ probe m P x = P A * P B := by
  have t := T i j hij
  let E := small f x
  have hs : 2*m ≤ E.card+1 := by
    have hh := t.bal.space
    rw [bag_card] at hh
    unfold E small
    rw [card_insert_of_notMem (by simp [core,ground,fill]),ground_card]
    omega
  have he : E ⊆ bag f i j := insert_subset hx (ground_sub _ _ _)
  have hg : ∃ R, ∃ A B, Good E m A ∧ Good E m B ∧ A ∩ B = {core x} ∧ P A * P B = R := by
    have hm := t.pos
    have h₀ := singleton_subset_iff.mpr (show core x ∈ E from mem_insert_self _ _)
    have h₁ : ({core x} : Finset (Token α f)).card ≤ m := by rwa [card_singleton]
    obtain ⟨A,ha,hxA⟩ := superset h₀ h₁ (by omega)
    have hxA' := singleton_subset_iff.mp hxA
    have h₂ : m + (A.erase (core x)).card ≤ E.card := by rw [card_erase_of_mem hxA',ha.2]; omega
    obtain ⟨B,hb,hxB,hd⟩ := avoid h₀ h₁
      (disjoint_singleton_left.mpr (notMem_erase (core x) A)) h₂
    refine ⟨_,A,B,ha,hb,Subset.antisymm (fun y hy => ?_) (subset_inter hxA hxB),rfl⟩
    obtain ⟨hya,hyb⟩ := mem_inter.mp hy
    by_contra hn
    exact disjoint_left.mp hd hyb (mem_erase.mpr ⟨mt mem_singleton.mpr hn, hya⟩)
  rw [probe,atom,value,dif_pos hg]
  obtain ⟨A,B,ha,hb,he',hf⟩ := Classical.choose_spec hg
  exact ⟨A,B,⟨ha.1.trans he,ha.2⟩,⟨hb.1.trans he,hb.2⟩,he',hf.symm⟩

theorem col_eq {x i j : α} (hij : valid G i j) (hx : core x ∈ bag f i j) :
    colPiece m P X x = piece (bag f i j) m P X (core x) := by
  obtain ⟨A,B,ha,hb,he,hf⟩ := probe_pair T hij hx
  rw [colPiece,hf]
  exact ((T i j hij).piece_eq ha hb he).symm

theorem probe_fix (i : α) : probe m P i * colPiece m P X i = colPiece m P X i := by
  have h : valid G i i := .inl rfl
  have hi := core_first f i i
  obtain ⟨A,B,ha,hb,he,hf⟩ := probe_pair T h hi
  rw [col_eq T h hi,hf]
  exact (T i i h).pair_fix ha hb he

theorem probe_off {i j : α} (he : i ≠ j) (hn : ¬G.Adj i j) :
    probe m P i * colPiece m P X j = 0 := by
  have h : valid G i j := .inr ⟨he,hn⟩
  have hi := core_first f i j
  have hj := core_second f i j
  obtain ⟨A,B,ha,hb,h₁,h₂⟩ := probe_pair T h hi
  rw [col_eq T h hj,h₂]
  exact (T i j h).pair_zero ha hb h₁ hj (by simp [core,he])

theorem stripFillers (u : α) (D : Finset (Token α f)) (hD : D ⊆ ground α f) :
    ∃ Y : End K W, (∀ i, Y * colPiece m P X i = colPiece m P X i) ∧
      ∀ x ∈ D, Y * piece (bag f u u) m P X x = 0 := by
  induction D using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert x D hd ih =>
    obtain ⟨Y,hy,hz⟩ := ih ((subset_insert _ _).trans hD)
    have hx := hD (mem_insert_self x D)
    have hu : valid G u u := .inl rfl
    have t := T u u hu
    have hc := t.bal.space
    have hh := card_pos.mpr ⟨_,hx⟩
    rw [bag_card] at hc
    obtain ⟨A,ha,hxA⟩ := superset (singleton_subset_iff.mpr hx) (m:=m)
      (by rw [card_singleton];exact t.pos) (by rw [ground_card] at hh ⊢;omega)
    refine ⟨Y*(1-P A),?_,?_⟩
    · intro i
      have h : valid G i i := .inl rfl
      have hg : Good (bag f i i) m A := ⟨ha.1.trans (ground_sub _ _ _),ha.2⟩
      have hn : core i ∉ A := fun ha' =>
        (show core i ∉ ground α f by simp [core,ground,fill]) (ha.1 ha')
      have hk : P A * colPiece m P X i = 0 := by
        rw [col_eq T h (core_first f i i)]
        exact (T i i h).kills hg (core_first _ _ _) hn
      rw [mul_assoc,sub_mul,one_mul,hk,sub_zero,hy]
    intro y hy'
    have hg : Good (bag f u u) m A := ⟨ha.1.trans (ground_sub _ _ _),ha.2⟩
    rw [mul_assoc,sub_mul,one_mul]
    by_cases h : y ∈ A
    · rw [t.fixes hg h,sub_self,mul_zero]
    have hyD := (mem_insert.mp hy').resolve_left (by
      rintro rfl; exact h (singleton_subset_iff.mp hxA))
    rw [t.kills hg (ground_sub _ _ _ (hD hy')) h,sub_zero,hz _ hyD]

variable [FiniteDimensional K W] [Nonempty α]

theorem reduced_space (hx : Near X 1 c) :
    ∃ Y : End K W, (∀ i, Y * colPiece m P X i = colPiece m P X i) ∧
      rk Y + f*(n-2*c) ≤ finrank K W := by
  obtain ⟨u⟩ := (inferInstance : Nonempty α)
  obtain ⟨Y,hy,hz⟩ := stripFillers T u (ground α f) (Subset.refl _)
  have t := T u u (.inl rfl)
  let S := ∑ i ∈ ground α f,picked (bag f u u) m P X i
  have hs : Y*S=0 := by
    unfold S
    rw [mul_sum]
    apply sum_eq_zero
    intro i hi
    rw [picked,select,←mul_assoc,←mul_assoc,hz i hi,zero_mul,zero_mul]
  have hl : f*(n-2*c) ≤ rk S := by
    unfold S
    rw [(t.picks.sum_rank (ground_sub f u u)).2]
    have hh (i) (hi : i ∈ ground α f) : n-2*c ≤ rk (picked (bag f u u) m P X i) := by
      rw [picked,select_rank (t.acts (ground_sub _ _ _ hi))]
      exact t.lower (ground_sub _ _ _ hi) hx rfl
    simpa [ground_card] using sum_le_sum hh
  have hk : LinearMap.range S ≤ LinearMap.ker Y := LinearMap.range_le_ker_iff.mpr hs
  exact ⟨Y,hy,(Nat.add_le_add_left (hl.trans (Submodule.finrank_mono hk)) _).trans_eq (rk_null Y)⟩

variable [Fintype α]

theorem recover (hx : Near X 1 c) :
    ∃ r ∈ rankSet K G (n-2*c), r + f*(n-2*c) ≤ finrank K W := by
  obtain ⟨Y,hy,hr⟩ := reduced_space T hx
  let Q (i : α) := select (colPiece m P X i) (probe m P i)
  have hq (i) : n-2*c ≤ rk (Q i) := by
    unfold Q
    rw [select_rank (probe_fix T _),col_eq T (Or.inl rfl) (core_first f i i)]
    exact (T i i (.inl rfl)).lower (core_first _ _ _) hx rfl
  choose R hR hRk h₁ h₂ using fun i => subproj (Q i) (select_id (probe_fix T i)) (hq i)
  have model : Model G (n-2*c) R := by
    refine ⟨hR,hRk,?_⟩
    intro i j he hn
    have h : Q i * Q j = 0 := select_zero (probe_off T he hn)
    rw [←h₂ i,←h₁ j,mul_assoc,←mul_assoc (Q i),h,zero_mul,mul_zero]
  have hf (i) : Y * Q i = Q i := by
    unfold Q
    rw [select,←mul_assoc,←mul_assoc,hy]
  obtain ⟨r,h,h'⟩ := model.inside Y (by intro i; rw [←h₁ i,←mul_assoc,hf])
  exact ⟨r,h,(Nat.add_le_add_right h' _).trans hr⟩

end
end RankGap.Kneser.Lift
