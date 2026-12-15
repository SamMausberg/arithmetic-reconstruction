import Arithmetic.Bases.FinalRow.RotaFourDef

/-!
# Packing unordered pairs of coordinates

The ten degree-two monomials on four coordinates are indexed by 0,..,9.
Their four-element subsets are ordered by their binary masks. Two packed
lookup tables implement this ranking and its inverse. Their correctness
on all masks is checked separately.
-/

namespace Rota.Field4

abbrev Word := Idx → Idx
abbrev Block := Word × Word

namespace Binary

def pairIdx (a b : Idx) : ℕ :=
  let m := max a.val b.val
  m * (m + 1) / 2 + min a.val b.val

def mask (f : Idx → ℕ) : ℕ :=
  (1 <<< f 0) ||| (1 <<< f 1) ||| (1 <<< f 2) ||| (1 <<< f 3)

def packTable : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd0ffffffffffffffffffffffffffffffcfffffffffffffffceffffffcdffcccbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcaffffffffffffffffffffffffffffffc9ffffffffffffffc8ffffffc7ffc6c5ffffffffffffffffffffffffffffffffc4ffffffffffffffc3ffffffc2ffc1c0ffffffffffffffffbfffffffbeffbdbcffffffffbbffbab9ffffb8b7ffb6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb5ffffffffffffffffffffffffffffffb4ffffffffffffffb3ffffffb2ffb1b0ffffffffffffffffffffffffffffffffafffffffffffffffaeffffffadffacabffffffffffffffffaaffffffa9ffa8a7ffffffffa6ffa5a4ffffa3a2ffa1ffffffffffffffffffffffffffffffffffffa0ffffffffffffff9fffffff9eff9d9cffffffffffffffff9bffffff9aff9998ffffffff97ff9695ffff9493ff92ffffffffffffffffffff91ffffff90ff8f8effffffff8dff8c8bffff8a89ff88ffffffffffff87ff8685ffff8483ff82ffffffff8180ff7fffffff7effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7dffffffffffffffffffffffffffffff7cffffffffffffff7bffffff7aff7978ffffffffffffffffffffffffffffffff77ffffffffffffff76ffffff75ff7473ffffffffffffffff72ffffff71ff706fffffffff6eff6d6cffff6b6aff69ffffffffffffffffffffffffffffffffffff68ffffffffffffff67ffffff66ff6564ffffffffffffffff63ffffff62ff6160ffffffff5fff5e5dffff5c5bff5affffffffffffffffffff59ffffff58ff5756ffffffff55ff5453ffff5251ff50ffffffffffff4fff4e4dffff4c4bff4affffffff4948ff47ffffff46ffffffffffffffffffffffffffffffffffffffffffff45ffffffffffffff44ffffff43ff4241ffffffffffffffff40ffffff3fff3e3dffffffff3cff3b3affff3938ff37ffffffffffffffffffff36ffffff35ff3433ffffffff32ff3130ffff2f2eff2dffffffffffff2cff2b2affff2928ff27ffffffff2625ff24ffffff23ffffffffffffffffffffffffffff22ffffff21ff201fffffffff1eff1d1cffff1b1aff19ffffffffffff18ff1716ffff1514ff13ffffffff1211ff10ffffff0fffffffffffffffffffff0eff0d0cffff0b0aff09ffffffff0807ff06ffffff05ffffffffffffffff0403ff02ffffff01ffffffffffffff00ffffffffffffffffffffffffffffff
def unpackTable : ℕ := 0xf03a0e4388e1382e0760d4348d1342d0730ca324c8b21c6314c4b11c330ac2706c1703b82d0b22c4b0ac1ac2a8a92a2a8698a5292a468ca2a89a1a85a0e709a26498a619625494a519324a92646916438e2348ca318b22a8a626896238721a866168561383a0d82e07781d0721c4709c16c1a8691a268598651926458c629896198560d705a1645896156154549515314a52546515434e1344c9314b12a4a526495234711a46516455134390d42d073c0e8390e2384d8350d2344cc328c9318c530cb82d0b22c4ac2a8a9298a528c9c268992589524c8e2348b21c781d0721c46c1a8691986518c5c168591585514c4e1344b11c3c0e8390d8350cc2e0b42b09c1e0741b05c0f

def pack (n : ℕ) : ℕ := (packTable >>> (8*n)) % 256
def unpack (j : ℕ) : ℕ := (unpackTable >>> (10*j)) % 1024

def code (u x : Word) : ℕ := pack (mask (fun i ↦ pairIdx (u i) (x i)))

def mark (b t : Block) : ℕ :=
  let c := code b.1 t.1
  let d := code b.2 t.2
  if c < 210 ∧ d < 210 then 1 <<< (c * 210 + d) else 0

def xorL {α : Type*} (l : List α) (f : α → ℕ) : ℕ :=
  l.foldr (fun a s ↦ f a ^^^ s) 0

def cert (G F : List Block) : ℕ :=
  xorL G (fun b ↦ xorL F (mark b))

end Binary
end Rota.Field4
