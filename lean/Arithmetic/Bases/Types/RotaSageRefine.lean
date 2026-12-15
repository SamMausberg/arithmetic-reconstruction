import Arithmetic.Bases.Types.RotaSageSpread
import Arithmetic.Bases.Types.RotaSageComplete

/-!
# Refinement by one colour

Take a coloured basis and a disjoint basis of a new colour. Spread the
old copies almost uniformly by colour. Their total load may vary across
the slots. Matroid partition fills each remaining deficit exactly.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    {R : Rank α} {c : α → κ} {M : Finset α} {K : Finset κ} {u : κ}
    {n t w : ℕ}

omit [DecidableEq α] in
lemma load_total (c : α → κ) (hs : ∀ x ∈ M, c x ∈ K) :
    ∑ v ∈ K, load c M v = M.card := by
  simpa only [sum_const,smul_eq_mul,mul_one] using
    sum_fiberwise_of_maps_to hs (fun _ ↦ (1 : ℕ))

omit [DecidableEq κ] in
private lemma dist_sum_le {f g : κ → ℕ} {z : ℕ}
    (h : ∀ v ∈ K, Nat.dist (f v) (g v) ≤ z) :
    Nat.dist (∑ v ∈ K, f v) (∑ v ∈ K, g v) ≤ z * K.card := by
  have h1 (v : κ) (hv : v ∈ K) : f v ≤ g v + z :=
    (Nat.dist_tri_right' _ _).trans (Nat.add_le_add_left (h v hv) _)
  have h2 (v : κ) (hv : v ∈ K) : g v ≤ f v + z :=
    (Nat.dist_tri_right _ _).trans (Nat.add_le_add_left (h v hv) _)
  have a := sum_le_sum h1
  have b := sum_le_sum h2
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm K.card] at a b
  unfold Nat.dist
  omega

lemma refine_colour [Fintype α] (hr : Bound R n) (hM : Basis R n M)
    (hK : ∀ x ∈ M, c x ∈ K) (hu : u ∉ K)
    (hB : Basis R n (univ.filter (fun x ↦ c x = u))) (hw : 0 < w) (t : ℕ) :
    ∃ U : Fin (t+w) → Finset α,
      (∀ i, Basis R n (U i)) ∧
      (∀ i, ∀ x ∈ U i, c x ∈ insert u K) ∧
      (∀ i v, v ∈ K →
        Nat.dist ((t+w) * load c (U i) v) (t * load c M v) ≤ t+w) ∧
      (∀ i, Nat.dist ((t+w) * load c (U i) u) (n*w) ≤ (t+w) * K.card) ∧
      ∀ x, freq U x = if c x = u then w else if x ∈ M then t else 0 := by
  have hm : 0 < t+w := Nat.add_pos_right t hw
  letI : NeZero (t+w) := ⟨hm.ne'⟩
  obtain ⟨P,hs,hf,hl⟩ := spread (ι := Fin (t+w)) c M
    (show t ≤ Fintype.card (Fin (t+w)) by simp)
  have hcover : Covers R n P t := by
    intro F
    rw [← rank_project hM.rank hr F]
    exact rank_cover _ (fun x hx ↦ (hf x hx).ge)
  have hsize (i) : (P i).card ≤ n := (card_le_card (hs i)).trans_eq hM.size
  let d (i) := n - (P i).card
  have hd (i) : (P i).card + d i = n := Nat.add_sub_of_le (hsize i)
  have htotal : ∑ i, d i = n*w := by
    have h := sum_congr (s₁ := univ) rfl (fun i _ ↦ hd i)
    rw [sum_add_distrib,freq_sum hs hf,hM.size,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,add_mul,mul_comm w] at h
    exact Nat.add_left_cancel h
  obtain ⟨Q,⟨hq,hdq,hfq⟩,hfull⟩ := Sage.complete_slots hr hB hcover
    (Fintype.card_fin _) htotal (fun i ↦ (hd i).le)
  have hpc (i) (x) (hx : x ∈ P i) : c x ∈ K := hK x (hs i hx)
  have hqc (i) (x) (hx : x ∈ Q i) : c x = u := (mem_filter.mp (hq i hx)).2
  have hdis (i) : Disjoint (P i) (Q i) := disjoint_left.mpr fun x hp hq' ↦
    hu ((hqc i x hq') ▸ hpc i x hp)
  let U (i) := P i ∪ Q i
  have huold (i) (v) (hv : v ∈ K) :
      Nat.dist ((t+w) * load c (U i) v) (t * load c M v) ≤ t+w := by
    have hnone : (Q i).filter (fun x ↦ c x = v) = ∅ :=
      filter_eq_empty_iff.mpr fun x hx he ↦ hu (by rw [← hqc i x hx,he]; exact hv)
    have he : load c (U i) v = load c (P i) v := by
      simp only [load,U,filter_union,hnone,union_empty]
    rw [he]
    simpa only [Fintype.card_fin] using load_dist c hs hf hl v i
  refine ⟨U,?_,?_,huold,?_,?_⟩
  · intro i
    refine ⟨?_,hfull i⟩
    rw [show U i = P i ∪ Q i from rfl,card_union_of_disjoint (hdis i),hdq,hd]
  · intro i x hx
    rcases mem_union.mp hx with hp | hq'
    · exact mem_insert_of_mem (hpc i x hp)
    · exact mem_insert.mpr (Or.inl (hqc i x hq'))
  · intro i
    have hbal (v : κ) (_ : v ∈ K) :
        Nat.dist ((t+w) * load c (P i) v) (t * load c M v) ≤ t+w := by
      simpa only [Fintype.card_fin] using load_dist c hs hf hl v i
    have hsbal := dist_sum_le hbal
    rw [← mul_sum,←mul_sum,load_total c (hpc i),load_total c hK,hM.size] at hsbal
    have hnone : (P i).filter (fun x ↦ c x = u) = ∅ :=
      filter_eq_empty_iff.mpr fun x hx he ↦ hu (he ▸ hpc i x hx)
    have hyes : (Q i).filter (fun x ↦ c x = u) = Q i :=
      filter_eq_self.mpr (hqc i)
    have he : load c (U i) u = d i := by
      simp only [load,U,filter_union,hnone,hyes,empty_union,hdq]
    rw [he,Nat.dist_eq_intro (m := (t+w) * (P i).card) (l := t*n)
      (by rw [←mul_add,add_comm (d i),hd,add_mul,mul_comm w,add_comm]),Nat.dist_comm]
    exact hsbal
  · intro x
    by_cases hx : c x = u
    · have he (i) : x ∈ U i ↔ x ∈ Q i := by
        have hnx : x ∉ P i := fun h ↦ hu (hx ▸ hpc i x h)
        simp only [U,mem_union,hnx,false_or]
      rw [if_pos hx]
      unfold freq
      simp_rw [he]
      exact hfq x (mem_filter.mpr ⟨mem_univ x,hx⟩)
    · have he (i) : x ∈ U i ↔ x ∈ P i := by
        have hnx : x ∉ Q i := fun h ↦ hx (hqc i x h)
        simp only [U,mem_union,hnx,or_false]
      rw [if_neg hx]
      unfold freq
      simp_rw [he]
      by_cases h : x ∈ M
      · rw [if_pos h]
        exact hf x h
      · have hnone (i) : x ∉ P i := fun hp ↦ h (hs i hp)
        simp [hnone,h]

end Rota.Dense
