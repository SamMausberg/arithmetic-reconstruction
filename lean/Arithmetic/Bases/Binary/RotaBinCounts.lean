import Arithmetic.Bases.Binary.RotaBinKeys

open Function
namespace Rota.Field5.Binary.Orbit

set_option maxRecDepth 6000
set_option maxHeartbeats 7000000

lemma use_eq {x : ℕ} (hx : x < 32) : use x = packed x := by
  have h (y : Fin 32) : use y.val = packed y.val := by
    fin_cases y <;> rfl
  exact h ⟨x,hx⟩

lemma spot_le (x : ℕ) : spot x ≤ 2^31 := by
  rw [spot,Nat.shiftLeft_eq,one_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

lemma key_lt (z : Idx → ℕ) : key z < 2^35 := by
  unfold key
  have h₀ := spot_le (z 0)
  have h₁ := spot_le (z 1)
  have h₂ := spot_le (z 2)
  have h₃ := spot_le (z 3)
  have h₄ := spot_le (z 4)
  omega

theorem rep_nodup : (reps.map key).Nodup := by
  have h : (reps.map key).IsChain (· > ·) := by decide +kernel
  exact h.pairwise.nodup

variable {z : Idx → ℕ}

lemma digits (hz : z ∈ reps) : ∀ j, z j < 32 := by
  have h := List.all_eq_true.mp reps_good z hz
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  intro j
  fin_cases j
  · exact h.1.1.1.1.1
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2

lemma allKeys_eq (hz : z ∈ reps) : allKeys z = pack 35 permList (weights z) := by
  simp only [allKeys,use_eq (digits hz _),packed,pack_add]
  rfl

lemma num_eq (hz : z ∈ reps) {k : ℕ} (hk : k ≤ 2^35) :
    num z k = permList.countP (fun p ↦ decide (k ≤ weights z p)) := by
  rw [num,allKeys_eq hz,total]
  exact pack_ge_eq _ _ _ _ (fun _ _ ↦ key_lt _) hk (by decide)

lemma maximal (hz : z ∈ reps) (p : Idx → Idx) (hp : p ∈ permList) :
    weights z p ≤ key z := by
  have h := List.all_eq_true.mp reps_good z hz
  have he : num z (key z+1) = 0 := by
    simp only [good,Bool.and_eq_true,beq_iff_eq] at h
    exact h.2
  rw [num_eq hz (key_lt z),List.countP_eq_zero] at he
  exact Nat.not_lt.mp (fun h' ↦ he p hp (decide_eq_true h'))

lemma num_inj {w : Idx → ℕ} (hz : z ∈ reps) (hw : w ∈ reps) (he : key z = key w) :
    z = w := List.inj_on_of_nodup_map rep_nodup hz hw he

lemma mem_permList (p : Perm) : (⇑p : Idx → Idx) ∈ permList := by
  classical
  let g (p : Perm) : Idx → Idx := p
  have hi : Injective g := fun _ _ he ↦ Equiv.ext (congrFun he)
  have he : permList.toFinset = Finset.univ.image g := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro q hq
      have hb := permList_bijective q (List.mem_toFinset.mp hq)
      exact Finset.mem_image.mpr ⟨Equiv.ofBijective q hb,Finset.mem_univ _,rfl⟩
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_perm,
      Fintype.card_fin,List.toFinset_card_of_nodup permList_nodup]
    decide
  rw [← List.mem_toFinset,he]
  exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩

end Rota.Field5.Binary.Orbit
