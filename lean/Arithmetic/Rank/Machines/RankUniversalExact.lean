import Arithmetic.Rank.Machines.RankUniversalLayout
import Arithmetic.Rank.Machines.RankUniversalLower

/-!
Exact finite witnesses over any field containing a suitable scalar.
-/
namespace RankUniversal
open LinearMap Module
open RankClock (diag mask starting splitPair joinPair same_slots mask_diff count route
  route_hit route_miss total)
open Tag (scale bit)
noncomputable section

variable {ι I K : Type*} [Field K] {p : Machine ι} {k : ℕ}
namespace Layout
variable (l : Layout p k I) (t : Tag K k)

def system : System p K (I → K) where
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
  X i := diag (t.reg p i ∘ l.a)
  B i := diag (bit p i ∘ l.a)
  C c := diag (fun i => (t.reg p c (l.a i)-1)⁻¹)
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
  init i x _ := l.init_code t i x
  test i x _ := l.test_code t i x
  test' i x _ := l.test_inv t i x
  step i x _ := by
    rw [t.op_diag]
    exact l.pull_clock _ _ (fun j _ => t.update_step p j i) x
  readUndo x _ y _ := l.read_undo x y
  readA x _ y _ := (l.read_active x y).1
  readFirst x _ y _ := l.read_bit _ (fun j h => ((p.emit_one j).mp h).1) x y
  readSecond x _ y _ := l.read_bit _ (fun j h => ((p.emit_one j).mp h).2) x y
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

theorem read_zero_mem (x : I → K) :
    x ∈ (l.system t).reader 0 ↔ ∀ i, l.b i ≠ some 0 → x i = 0 := by
  simp only [System.reader,Submodule.mem_inf,RankClock.mem_fixed,mem_agree,pow_zero,
    End.one_apply,weight]
  change (diag (mask l.b) x = x ∧ diag (t.time ∘ l.b) x = x) ∧
    diag (t.code ∘ l.b) x = x ↔ _
  constructor
  · rintro ⟨⟨ha,hb⟩,_⟩ i h
    have h₁ := congrFun ha i
    have h₂ := congrFun hb i
    cases hi : l.b i with
    | none => simpa [mask,hi] using h₁.symm
    | some j =>
      have hj : j ≠ 0 := by rintro rfl; exact h hi
      have he : t.z^j * x i = x i := by simpa [hi,Tag.time] using h₂
      have hn := t.good j (Nat.pos_of_ne_zero hj) (l.bounded' i _ hi).le
      exact (mul_eq_zero.mp (show (t.z^j-1)*x i = 0 by rw [sub_one_mul,he,sub_self])).resolve_left
        (sub_ne_zero.mpr hn)
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩ <;> funext i <;> by_cases hi : l.b i = some 0
    · simp [mask,hi]
    · simp [h i hi]
    · simp [Tag.time,hi]
    · simp [h i hi]
    · simp [Tag.code,hi,weight]
    · simp [h i hi]

theorem read_zero_count [Fintype I] :
    (l.system t).v 0 = count l.b 0 := by
  let T := {i : I // l.b i = some 0}
  let e : T ↪ I := Function.Embedding.subtype _
  let f : (T → K) →ₗ[K] (I → K) := route (Function.Embedding.refl T) e
  have hf (x : T → K) (u : T) : f x (e u) = x u := route_hit _ _ _ _
  have hi : Function.Injective f := by
    intro x y h
    funext u
    rw [← hf x u,← hf y u,h]
  have hr : LinearMap.range f = (l.system t).reader 0 := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      apply (l.read_zero_mem t _).mpr
      intro i h
      exact route_miss _ _ _ _ (by rintro ⟨u,rfl⟩; exact h u.2)
    · intro x h
      refine ⟨x ∘ e,?_⟩
      funext i
      by_cases hq : l.b i = some 0
      · exact hf (x ∘ e) ⟨i,hq⟩
      · rw [(l.read_zero_mem t x).mp h i hq]
        exact route_miss _ _ _ _ (by rintro ⟨u,rfl⟩; exact hq u.2)
  rw [System.v,←hr,LinearMap.finrank_range_of_inj hi,finrank_pi]
  rfl

end Layout

theorem exact_reward (p : Machine ι) (t : Tag K k) :
    ∃ s : System p K (Fin (total k) → K), s.G = ⊤ ∧ s.score = 1-p.reward k := by
  obtain ⟨l,hl⟩ := layout_exists p k
  have hp : 0 < total k := by unfold total; positivity
  refine ⟨l.system t,rfl,?_⟩
  have hz : (l.system t).loss = 0 := by
    rw [System.loss]
    change _ - finrank K (⊤ : Submodule K (Fin (total k) → K)) = 0
    rw [finrank_top,Nat.sub_self]
  have hb := (l.system t).v_bound 0
  have hpos : 0 < (total k:ℝ) := Nat.cast_pos.mpr hp
  rw [System.score,System.rawCost,hz,mul_zero,add_zero,Nat.cast_sub hb,
    l.read_zero_count t,hl,p.read_zero,finrank_pi,Fintype.card_fin,
    div_eq_iff hpos.ne']
  ring

end
end RankUniversal
