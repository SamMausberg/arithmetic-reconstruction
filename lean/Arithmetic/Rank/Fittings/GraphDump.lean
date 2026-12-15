import Arithmetic.Rank.Fittings.Graph

/-! Canonical JSON comparison for the graph in this chapter. Run via verify.py. -/

namespace RankGap.Graph922

open RankGap Letter

def bodyName : Body → String
  | .b1 => "B1" | .b2 => "B2" | .b3 => "B3"
  | .c12 => "C12" | .c13 => "C13" | .c21 => "C21"
  | .c23 => "C23" | .c31 => "C31" | .c32 => "C32"
  | .r12 => "R12" | .r13 => "R13" | .r21 => "R21"
  | .r23 => "R23" | .r31 => "R31" | .r32 => "R32"
  | .t12 => "T12" | .t13 => "T13" | .t21 => "T21"
  | .t23 => "T23" | .t31 => "T31" | .t32 => "T32"
  | .u => "U"

def letterName : Letter → String
  | ref => "1" | A => "A" | C => "C" | T => "T" | D => "D" | E => "E"
  | F => "F" | G => "G" | H => "H" | R => "R"

def sideName : Side → String
  | .x => "01" | .y => "12" | .z => "02"

def bit (b : Bool) : String := if b then "1" else "0"

def nodeName : Node → String
  | .w (i,h) => "w" ++ toString i.val ++ "." ++ bit h
  | .arm (k,l,h) =>
    sideName (side k) ++ "." ++ letterName (letter k) ++ ":" ++ bodyName l ++ ":" ++ bit h
  | .fine (f,h,l) =>
    "12." ++ (if f then "R" else "1") ++ ".part" ++ bit h ++ ":" ++ bodyName l ++ ":0"
  | .test (c,h) =>
    let (x,y,z) := triple c
    "test." ++ letterName x ++ letterName y ++ letterName z ++ "." ++ bit h

def dump : IO String := do
  let names := ((enum Node).map nodeName).toArray.qsort (· < ·)
  let ids := Std.HashMap.ofList names.toList.zipIdx
  unless names.size == 922 && ids.size == 922 do
    throw <| IO.userError "Wrong vertex count or noninjective naming"
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for (x,y) in constraints do
    let a := ids.get! (nodeName x)
    let b := ids.get! (nodeName y)
    if a == b then throw <| IO.userError "Self nonedge"
    seen := seen.insert (min a b, max a b)
  unless seen.size == 7373 do throw <| IO.userError "Wrong nonedge count"
  let sorted := seen.toList.toArray.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
  let cols := names.toList.map String.quote
  let pairs := sorted.toList.map (fun (a,b) => "[" ++ toString a ++ "," ++ toString b ++ "]")
  return "{\"vertices\":[" ++ String.intercalate "," cols ++ "],\"nonedges\":[" ++
    String.intercalate "," pairs ++ "]}\n"

end RankGap.Graph922

def GraphDump.compare (args : List String) : IO Unit := do
  let graph ← RankGap.Graph922.dump
  match args with
  | [] => IO.print graph
  | [path] =>
    unless graph == (← IO.FS.readFile path) do
      throw <| IO.userError "Export differs from the supplied graph file"
    IO.println "Exact match: 922 vertices, 7373 nonedges, 417208 edges."
  | _ => throw <| IO.userError "Expected zero or one filename"
