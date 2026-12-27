/-
The driver of `cargo xtask formal vectors` for the replay module
`KalyxVectorsReplay`, whose name xtask writes in each place of this file:
a plain file, `Vectors.lean` or a numbered one, in the stage. For
each vector of the vector file, its first argument, it writes the id and
the output of `replay` for the input to the result file, its second; for
a line that is not an id, an input and an output, it writes an empty line,
so that the comparison names that vector. No vector depends on another, so
parts of 64 lines run at once; their results keep the order of the file.
-/
import KalyxVectorsReplay

/-- The line of the result file for the line `line` of the vector file. -/
def answer (line : String) : String :=
  match line.splitOn "\t" with
  | [id, input, _] => id ++ "\t" ++ KalyxVectorsReplay.replay input ++ "\n"
  | _ => "\n"

def main (args : List String) : IO UInt32 := do
  let [vectors, results] := args | return 2
  let lines := (← IO.FS.lines vectors).filter (!·.startsWith "#")
  let parts := (List.range ((lines.size + 63) / 64)).map fun part =>
    Task.spawn fun _ => String.join ((lines.extract (64 * part) (64 * part + 64)).toList.map answer)
  IO.FS.writeFile results (String.join (parts.map Task.get))
  return 0
