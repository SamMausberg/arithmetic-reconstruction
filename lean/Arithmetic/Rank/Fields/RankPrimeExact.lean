import Arithmetic.Rank.Fields.RankPrimeDate

/-!
All additional tests are exact on the same finite layout. Its reader
and hence its attained finite-prefix score are unchanged.
-/
namespace RankUniversal.Calendar
open LinearMap Module
open RankClock (diag mask starting splitPair joinPair same_slots mask_diff count total)
open Tag (scale bit)
noncomputable section

variable {ι κ I K : Type*} [Field K] {m k : ℕ} [CharP K m]
    {p : Schedule ι} {q : Machine κ} {f : ι → κ}
    (l : Layout q k I) (t : Tag K k) (r : p.Tracks m q f)

def actual : System p K (I → K) where
  G := ⊤
  Z := scale t.z
  Z' := scale t.z⁻¹
  A := diag (mask l.a)
  P := diag (mask (starting ∘ l.a))
  H := diag (t.time ∘ l.a)
  Y := diag (fun i => (t.time (l.a i)-1)⁻¹)
  F := diag (t.code ∘ l.a)
  V := diag (fun i => (t.code (l.a i))⁻¹)
  S := l.start.push.comp joinPair
  S' := splitPair.comp l.start.pull
  U := l.clock.push.comp joinPair
  J := splitPair.comp l.clock.pull
  X i := diag (t.reg q (f i) ∘ l.a)
  B i := diag (bit q (f i) ∘ l.a)
  C c := diag (fun i => (t.reg q (f c) (l.a i)-1)⁻¹)
  O := diag (date K ∘ l.a)
  Q := diag (event K m ∘ l.a)
  Q' := diag (fun i => (date K (l.a i))⁻¹)
  D := diag (mask l.b)
  L := diag (t.time ∘ l.b)
  T := diag (t.code ∘ l.b)
  R := l.readMap
  M := l.readBack
  inv x _ := by rw [Tag.scale_apply,Tag.scale_apply,inv_smul_smul₀ t.nz]
  weightInv x _ := l.cancel_code t x
  kill x _ := l.kill_code t x
  detect x _ := l.detect_code t x
  start x _ y _ := same_slots _ x y
  undo x _ y _ := by
    rw [mask_diff,mask_diff]
    exact same_slots _ x y
  active x _ y _ := l.active_clock x y
  clock x _ y _ := l.time_clock t x y
  weightClock x _ y _ := l.weight_clock t x y
  init i x _ := l.init_code t (f i) x
  test i x _ := l.test_code t (f i) x
  test' i x _ := l.test_inv t (f i) x
  step i x _ := advance_date l t r i x
  initO x _ := init_date l x
  stepO x _ := step_date l x
  hitO x _ := hit_date l x
  missO x _ := miss_date l x
  readUndo x _ y _ := l.read_undo x y
  readA x _ y _ := (l.read_active x y).1
  readFirst x _ y _ := l.read_bit (f p.first) (fun j h => by rw [r.first]; exact ((q.emit_one j).mp h).1) x y
  readSecond x _ y _ := l.read_bit (f p.second) (fun j h => by rw [r.second]; exact ((q.emit_one j).mp h).2) x y
  readD x _ y _ := (l.read_active x y).2
  readClock x _ y _ := l.read_clock t x y
  readWeight x _ y _ := l.read_weight t x y
  commP x _ := by rw [Tag.scale_apply,map_smul,map_smul]; rfl
  commB i x _ := by rw [Tag.scale_apply,map_smul,map_smul]; rfl
  commU x _ y _ := by rw [Tag.scale_apply,Tag.scale_apply,← Prod.smul_mk,map_smul]; rfl
  commF x _ y _ := by
    rw [Tag.scale_apply,Tag.scale_apply,map_smul,map_smul,← Prod.smul_mk,map_smul,map_smul]
    rfl
  commJ x _ := by rw [Tag.scale_apply,map_smul]; rfl
  commT x _ := by rw [Tag.scale_apply,map_smul]; rfl
  commR x _ y _ := by rw [Tag.scale_apply,Tag.scale_apply,← Prod.smul_mk,map_smul]; rfl

theorem read_count [Fintype I] : (actual l t r).v 0 = count l.b 0 :=
  l.read_zero_count t

include t r in
theorem exact_reward :
    ∃ s : System p K (Fin (total k) → K), s.G = ⊤ ∧ s.score = 1-q.reward k := by
  obtain ⟨l,hl⟩ := layout_exists q k
  have hp : 0 < total k := by unfold total; positivity
  refine ⟨actual l t r,rfl,?_⟩
  have hz : (actual l t r).loss = 0 := by
    rw [System.loss]
    change _ - finrank K (⊤ : Submodule K (Fin (total k) → K)) = 0
    rw [finrank_top,Nat.sub_self]
  have hb := (actual l t r).v_bound 0
  have hpos : 0 < (total k:ℝ) := Nat.cast_pos.mpr hp
  rw [System.score,System.rawCost,hz,mul_zero,add_zero,Nat.cast_sub hb,
    read_count,hl,q.read_zero,finrank_pi,Fintype.card_fin,
    div_eq_iff hpos.ne']
  ring

end
end RankUniversal.Calendar
