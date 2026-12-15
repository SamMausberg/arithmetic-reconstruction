import Arithmetic.Bases.Exchanges.RotaTreeGain

/-!
# A swap with a separately reserved repair
-/
noncomputable section
namespace Rota.Girth.Pivot
open Set Matroid
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l r : ι} {S A B T E : Set ι} {H : Set α} {z : α}

variable [Fintype ι]

lemma Gain.win (h : Gain M Y Z j T) (he : ∀ r, U r j = Z r j)
    (hs : score M Y + rk M (col Z j) ≤ score M U + rk M (col Y j)) :
    Win M Y U j T := by
  cases h with
  | increase hi => exact Or.inl (by omega)
  | expose hq hsp ha hf =>
    rcases lt_or_ge (score M Y) (score M U) with hlt|hle
    · exact Or.inl hlt
    obtain ⟨k,hk,hk'⟩ := ha
    refine Or.inr ⟨by omega,?_,⟨k,hk,(same_active he).mpr hk'⟩,fun r hr hn => ?_⟩
    · rwa [same_col he]
    rw [same_face he]
    exact hf r hr (fun h => hn ((same_active he).mpr h))

variable [Fintype α]

lemma Boundary.spend (h : Boundary M c P X n) (hY : Layout c Y)
    (hj : j ∈ S) (hb : j ∉ B) (hl : l ≠ j) (hp : ¬ P i j) (hp' : ¬ P i l)
    (ha : active M Y j i) (hgoal : Aim M Y j T H) (ho : Y i l ∉ H)
    (repair : Loss M Y (turn Y i j l) l i →
      ∃ U, Safe c P S B (turn Y i j l) U ∧ score M (turn Y i j l) < score M U) :
    ∃ U, Safe c P S (insert j (insert l B)) Y U ∧ Win M Y U j T := by
  let Z := turn Y i j l
  have hZ : Safe c P S {j,l} Y Z := safe_turn hY hp hp' S
  have hg := h.gain hY ha hgoal ho
  have hs : score M Z + rk M (col Y j) + rk M (col Y l) =
      score M Y + rk M (col Z j) + rk M (col Z l) := score_turn _ _ i hl.symm
  have hsub : ({j,l} : Set ι) ⊆ insert j (insert l B) :=
    fun _ hx => hx.imp id (fun h => Or.inl h)
  rcases lt_or_ge (rk M (col Z l)) (rk M (col Y l)) with hd|hd
  · have hm := h.loss hY hd
    obtain ⟨U,hU,hu⟩ := repair hm
    have hloss : rk M (col Z l) + 1 = rk M (col Y l) := hm.minus
    change score M Z < score M U at hu
    change Gain M Y Z j T at hg
    refine ⟨U,hZ.then_do hU hsub (fun _ h => Or.inr (Or.inr h)),?_⟩
    exact hg.win (hU.keep j hj hb) (by omega)
  · change Gain M Y Z j T at hg
    exact ⟨Z,hZ.weaken hsub,hg.win (fun _ => rfl) (by omega)⟩

omit [Fintype α] in
lemma Boundary.repair (h : Boundary M c P X n) (hY : Layout c Y) (hx : fixes X P Y)
    (hS : S.ncard ≤ n/100) (hd : ¬ M.IsBase (col Y j))
    (hsp : Sparse n (M.closure (col Y j))) :
    ∃ U, Safe c P S {j} Y U ∧ score M Y < score M U := by
  obtain ⟨U,hU,hf,hq,hk⟩ := h.repair_many hY hx hS hd hsp
  exact ⟨U,⟨hU,hf,hk⟩,hq⟩

lemma Boundary.leaf (h : Boundary M c P X n) (hY : Layout c Y) (hx : fixes X P Y)
    (hS : S.ncard ≤ n/100) (hj : j ∈ S) (hd : ¬ M.IsBase (col Y j))
    (ha : ∀ k ∈ T, ¬ active M Y j k) (hg : Aim M Y j T H) (hsp : Sparse n H) :
    ∃ U, Safe c P S {j} Y U ∧ Win M Y U j T := by
  rcases hg with he|⟨k,hk,hk'⟩
  · obtain ⟨U,hU,hq⟩ := h.repair hY hx hS hd
      ((Nat.mul_le_mul_left 8 (Set.ncard_le_ncard he)).trans_lt hsp)
    exact ⟨U,hU,Or.inl hq⟩
  obtain ⟨i,l,hlS,hl,hp,hp',hi,ho,hf⟩ := h.flex_helper hY hx hS hd (ha k hk)
    ((Nat.mul_le_mul_left 8 (Set.ncard_le_ncard hk')).trans_lt hsp)
  have hgoal : Aim M Y j T (face M Y j k) := Or.inr ⟨k,hk,Set.Subset.rfl⟩
  have hfix : Loss M Y (turn Y i j l) l i →
      ∃ U, Safe c P S {l} (turn Y i j l) U ∧ score M (turn Y i j l) < score M U := by
    intro hloss
    apply h.repair (turn_layout hY i j l) (turn_fixes hx hp hp') hS hloss.defect
    rw [hloss.span]
    exact hf.resolve_left hloss.essential
  obtain ⟨U,hU,hwin⟩ := h.spend hY hj (show j ∉ ({l} : Set ι) from hl.symm)
    hl hp hp' hi hgoal ho hfix
  refine ⟨U,⟨hU.layout,hU.fixed,?_⟩,hwin⟩
  intro r hr hrj
  apply hU.keep r hr
  have hrl : r ≠ l := fun e => hlS (e ▸ hr)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨hrj,hrl,hrl⟩

end Rota.Girth.Pivot
