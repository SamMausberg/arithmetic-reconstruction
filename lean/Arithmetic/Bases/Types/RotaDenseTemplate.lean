import Arithmetic.Bases.Types.RotaSageRefine

/-!
# Templates for any positive integral weight vector

We insert one colour at a time. Each old basis yields a block of new
bases, with the old and new copies in the required proportions. The
old quota errors increase by at most one unit per stage. The new colour
absorbs the simultaneous rounding errors, at most one per old colour.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

variable {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq α] [DecidableEq κ]

omit [Fintype κ] in
private lemma partial_template (R : Rank α) (n : ℕ) (c : α → κ) (s : κ → ℕ)
    (hr : Bound R n) (hb : ∀ u, Basis R n (univ.filter (fun x ↦ c x = u)))
    (hs : ∀ u, 0 < s u) (K : Finset κ) (S : ℕ)
    (hS : ∑ u ∈ K, s u = S) (hS' : 0 < S) :
    ∃ H : ℕ, 0 < H ∧ H ≤ S ^ K.card ∧ ∃ U : Fin H → Finset α,
      (∀ i, Basis R n (U i)) ∧ (∀ i, ∀ x ∈ U i, c x ∈ K) ∧
      (∀ i u, u ∈ K → Nat.dist (S * load c (U i) u) (n * s u) ≤ S * K.card) ∧
      (∀ x, c x ∈ K → S * freq U x = H * s (c x)) := by
  induction K using Finset.induction_on generalizing S with
  | empty => simp only [sum_empty] at hS; omega
  | @insert u K hu ih =>
    rw [sum_insert hu,add_comm] at hS
    by_cases hk : K = ∅
    · subst K
      simp only [sum_empty,zero_add] at hS
      subst S
      let B := univ.filter (fun x ↦ c x = u)
      have hc (x) (hx : x ∈ B) : c x = u := (mem_filter.mp hx).2
      refine ⟨1,Nat.zero_lt_one,?_,fun _ ↦ B,fun _ ↦ hb u,?_,?_,?_⟩
      · simpa using hs u
      · exact fun _ x hx ↦ mem_insert.mpr (Or.inl (hc x hx))
      · intro i v hv
        obtain rfl : v = u := by simpa using hv
        have he : load c B v = n := by
          unfold load
          rw [filter_eq_self.mpr hc]
          exact (hb v).size
        rw [he,mul_comm, Nat.dist_self]
        exact Nat.zero_le _
      · intro x hx
        have he : c x = u := by simpa using hx
        have hx' : x ∈ B := mem_filter.mpr ⟨mem_univ x,he⟩
        simp [freq,hx',he]
    · let t := ∑ v ∈ K, s v
      let w := s u
      have ht : 0 < t := sum_pos (fun v _ ↦ hs v) (nonempty_iff_ne_empty.mpr hk)
      have hw : 0 < w := hs u
      obtain ⟨H,hH,hH',M,hM,hK,hq,hf⟩ := ih t rfl ht
      have he : S = t+w := hS.symm
      clear hS
      subst S
      choose V hvb hvc hvo hvn hvf using
        (fun i ↦ refine_colour hr (hM i) (hK i) hu (hb u) hw t)
      let e : Fin (H*(t+w)) ≃ Fin H × Fin (t+w) :=
        Fintype.equivOfCardEq (by simp)
      let U (i : Fin (H*(t+w))) := V (e i).1 (e i).2
      have hfreq (x) : freq U x = ∑ i, freq (V i) x := by
        unfold freq
        rw [←Fintype.sum_prod_type (fun p : Fin H × Fin (t+w) ↦ if x ∈ V p.1 p.2 then 1 else (0:ℕ))]
        exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      have hw' : t ≤ t+w := Nat.le_add_right _ _
      refine ⟨H*(t+w),Nat.mul_pos hH (Nat.add_pos_left ht _),?_,U,
        fun i ↦ hvb _ _,fun i ↦ hvc _ _,?_,?_⟩
      · rw [card_insert_of_notMem hu,pow_succ]
        exact Nat.mul_le_mul_right _ (hH'.trans (Nat.pow_le_pow_left hw' _))
      · intro i v hv
        rw [card_insert_of_notMem hu,mul_add,mul_one]
        rcases mem_insert.mp hv with rfl | hv
        · exact (hvn _ _).trans (Nat.le_add_right _ _)
        · have h1 := hvo (e i).1 (e i).2 v hv
          have h2 := (hq (e i).1 v hv).trans (Nat.mul_le_mul_right K.card hw')
          rw [add_comm ((t+w) * K.card)]
          exact (Nat.dist.triangle_inequality _ _ _).trans (Nat.add_le_add h1 h2)
      · intro x hx
        rw [hfreq]
        simp_rw [hvf]
        by_cases he : c x = u
        · simp only [he,↓reduceIte,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
          change (t+w) * (H*w) = H*(t+w)*w
          ring
        · have hx' : c x ∈ K := (mem_insert.mp hx).resolve_left he
          have heq (i) : (if x ∈ M i then t else 0) =
              t * (if x ∈ M i then 1 else 0) := by split <;> simp
          simp only [he,↓reduceIte,heq,←mul_sum]
          change (t+w) * (t * freq M x) = H*(t+w)*s (c x)
          rw [hf x hx']
          ring

theorem template (R : Rank α) (n : ℕ) (c : α → κ) (s : κ → ℕ) (S : ℕ)
    (hr : Bound R n) (hb : ∀ u, Basis R n (univ.filter (fun x ↦ c x = u)))
    (hs : ∀ u, 0 < s u) (hS : ∑ u, s u = S) (hS' : 0 < S) :
    ∃ H : ℕ, 0 < H ∧ H ≤ S ^ Fintype.card κ ∧
      ∃ U : Fin H → Finset α, Template R n c s S H U := by
  obtain ⟨H,hH,hH',U,hb',_,hq,hf⟩ := partial_template R n c s hr hb hs _ S hS hS'
  rw [card_univ] at hH' hq
  exact ⟨H,hH,hH',U,hb',fun i u ↦ hq i u (mem_univ _),fun x ↦ hf x (mem_univ _)⟩

end Rota.Dense
