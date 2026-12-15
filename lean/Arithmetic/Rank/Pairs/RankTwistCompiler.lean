import Arithmetic.Rank.Pairs.RankTwistLocal
import Arithmetic.Rank.Comparisons.RankHomEmit

/-!
The compiler looks up a constant-size Boolean table. A universal
two-coordinate fixture suffices to compute any entry of the table.
-/
noncomputable section
namespace RankTwist
set_option synthInstance.maxSize 4096
open RankHom RankUniversal.Graphs

abbrev Label := Shape × ℕ
abbrev Bits := Bool × Bool × Bool
abbrev Input := Fin 3 × Shape × Shape × Bool × Bits

def fixture (b : Bits) : Matrix3 (Fin 2) :=
  fun i => Matrix.of fun _ _ => if ![b.1,b.2.1,b.2.2] i then 1 else 0

def test (c : Input) := decide (output (fixture c.2.2.2.2) c.1 (fill c.2.1 (0 : Fin 2))
  (fill c.2.2.1 (if c.2.2.2.1 then 0 else 1)) = 1)

def bit (S : Support) (i : Fin 3) (p q : Label) :=
  test (i,p.1,q.1,decide (p.2 = q.2),decide ((0,p.2,q.2) ∈ S),
    decide ((1,p.2,q.2) ∈ S),decide ((2,p.2,q.2) ∈ S))

def tags := (Finset.univ : Finset Shape).toList
def labels (n : ℕ) := tags ×ˢ List.range n

def names (n : ℕ) : Lists (labels n) (fun p : Shape × Fin n => (p.1,p.2.val)) :=
  Lists.product (show Lists tags id by intro a; simp [tags]) (Lists.range n)

def size (n : ℕ) := (labels n).length

theorem distinct (n : ℕ) : (labels n).Nodup :=
  List.Nodup.product (Finset.nodup_toList _) List.nodup_range

def equiv (n : ℕ) : Tripled (Fin n) (Fin n) ≃ Fin (size n) :=
  (shapes (Fin n)).symm.trans ((names n).equiv (by
    intro p q hpq
    exact Prod.ext (Prod.mk.inj hpq).1 (Fin.ext (Prod.mk.inj hpq).2)) (distinct n))

theorem size_eq (n : ℕ) : size n = 300*n := by
  simp [size,labels,List.length_product,tags,Shape,Tripled,Space,Orbit.Radical.Layer]

def render (n : ℕ) (S : Support) : Support :=
  let g := labels n
  ((List.finRange 3 ×ˢ (g ×ˢ g)).filter fun p => bit S p.1 p.2.1 p.2.2).map
    fun p => (p.1.val,Render.atPos g p.2.1,Render.atPos g p.2.2)

def compile (s : Code) : Code := (size s.1,render s.1 s.2.1,render s.1 s.2.2)

theorem listed (n : ℕ) (S : Support) {i : Fin 3} {p q : Label}
    (hp : p ∈ labels n) (hq : q ∈ labels n) :
    (i.val,Render.atPos (labels n) p,Render.atPos (labels n) q) ∈ render n S ↔ bit S i p q = true := by
  rw [render,List.mem_map]
  constructor
  · rintro ⟨⟨t,a,b⟩,h,he⟩
    obtain ⟨hm,hb⟩ := List.mem_filter.mp h
    obtain ⟨_,hab⟩ := List.mem_product.mp hm
    obtain ⟨ha,hb'⟩ := List.mem_product.mp hab
    obtain ⟨ht,hrest⟩ := Prod.mk.inj he
    have ea : a = p := (List.idxOf_inj ha hp).mp (Prod.mk.inj hrest).1
    have eb : b = q := (List.idxOf_inj hb' hq).mp (Prod.mk.inj hrest).2
    have et : t = i := Fin.ext ht
    subst a b t
    exact hb
  · intro h
    exact ⟨(i,p,q),List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨List.mem_finRange _,List.mem_product.mpr ⟨hp,hq⟩⟩,h⟩,rfl⟩

theorem lookup (n : ℕ) (S : Support) (i : Fin 3) (a b : Shape) (x y : Fin n) :
    bit S i (a,x.val) (b,y.val) = true ↔
      output (decode n S) i (fill a x) (fill b y) = 1 := by
  let bits : Bits := (decide ((0,x.val,y.val) ∈ S),
    decide ((1,x.val,y.val) ∈ S),decide ((2,x.val,y.val) ∈ S))
  let w : Fin 2 := if decide (x.val = y.val) then 0 else 1
  have h : Agrees (decode n S) (fixture bits) x y 0 w := by
    constructor
    · by_cases e : x=y <;> simp [w,Fin.val_inj,e]
    · intro t
      fin_cases t <;> simp [decode,fixture,bits]
  rw [h.result i a b]
  exact decide_eq_true_iff

end RankTwist
