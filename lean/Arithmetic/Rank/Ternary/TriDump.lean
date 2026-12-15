import Arithmetic.Rank.Ternary.TriList

/-! Canonical JSON comparison for the graph in this chapter. Run via verify.py. -/
namespace RankGap.Ternary.Export

open Graph922

def fixedName : Slot → String
  | .inl i => "P" ++ toString i.val
  | .inr .b1 => "B0" | .inr .b2 => "B1" | .inr .b3 => "B2"
  | .inr .r12 => "R01" | .inr .r13 => "R02"
  | .inr .r21 => "R10" | .inr .r23 => "R12"
  | .inr .r31 => "R20" | .inr .r32 => "R21"
  | .inr .c12 => "C01" | .inr .c13 => "C02"
  | .inr .c21 => "C10" | .inr .c23 => "C12"
  | .inr .c31 => "C20" | .inr .c32 => "C21"
  | .inr .t12 => "T01" | .inr .t13 => "T02"
  | .inr .t21 => "T10" | .inr .t23 => "T12"
  | .inr .t31 => "T20" | .inr .t32 => "T21"
  | .inr .u => "U"

def symbolName : Atom Switch.Var → String
  | .zero => "0" | .one => "1"
  | .var .A => "A" | .var .C => "C" | .var .T => "T" | .var .S => "S"
  | .var .B => "B" | .var .D => "D" | .var .U => "U" | .var .J => "J"
  | .var .W => "W" | .var .X => "X" | .var .H => "H"

def gateName : Switch.Test → String
  | .square => "AA=D" | .left => "TA=U" | .right => "DT=U"
  | .invert => "ST=1" | .comm1 => "CD=J" | .comm2 => "DC=J"
  | .ca => "CA=W" | .ac => "AC=X" | .subtract => "H+X=W" | .out => "HB=1"

def name : Example94.Label → String
  | .fixed l => fixedName l
  | .master x => "master." ++ symbolName x
  | .reader1 x => "reader1." ++ symbolName x
  | .reader2 x => "reader2." ++ symbolName x
  | .primary i => "primary." ++ gateName i
  | .calibrate i => "calibrate." ++ gateName i
  | .column i => "column." ++ gateName i

def export94 : IO String := do
  let names := ((enum Example94.Label).map name).toArray.qsort (· < ·)
  let ids := Std.HashMap.ofList names.toList.zipIdx
  unless names.size == 94 && ids.size == 94 do
    throw <| IO.userError "Wrong vertex count or noninjective naming"
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for (x,y) in forbidden Example94.system do
    let a := ids.get! (name x)
    let b := ids.get! (name y)
    if a == b then throw <| IO.userError "Self nonedge"
    seen := seen.insert (min a b,max a b)
  let sorted := seen.toList.toArray.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
  let cols := names.toList.map String.quote
  let pairs := sorted.toList.map (fun (a,b) => "[" ++ toString a ++ "," ++ toString b ++ "]")
  return "{\"vertices\":[" ++ String.intercalate "," cols ++ "],\"nonedges\":[" ++
    String.intercalate "," pairs ++ "]}\n"

end RankGap.Ternary.Export

def TriDump.compare (args : List String) : IO Unit := do
  let graph ← RankGap.Ternary.Export.export94
  match args with
  | [] => IO.print graph
  | [path] =>
    unless graph == (← IO.FS.readFile path) do
      throw <| IO.userError "Export differs from the supplied graph file"
    IO.println "Exact match with the canonical 94-vertex graph."
  | _ => throw <| IO.userError "Expected zero or one filename"
