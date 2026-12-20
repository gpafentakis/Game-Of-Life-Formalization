import Mathlib.Algebra.Group.Nat.Defs

/-!
# Tiles kept in their own files

A tile's data lives in a plain-text file: the box bounds and the decimal numeral of its bit string
as `key value` pairs (`xMin 18 xMax 148 yMin 2 yMax 103 bits 1319…`), or several tiles one per line,
each line starting with the tile's name (`Hardware/bits/registerShapes.txt`). Bit `r * cols + c` is
cell `(xMin + r, yMin + c)` (the layout of `bitvecToFinset`); the numeral must be below `2 ^ (rows *
cols)`.

`tile_file forkBody "bits/forkBody.txt"` (path relative to the source) defines, as if written out,
`forkBody_box`, `forkBody_bits` and `forkBody := bitvecToFinset forkBody_box forkBody_bits`; nothing
is computed, so `decide` sees the same terms. With `BitCert` in scope it also states, in the simp
set `bitcert`, that the tile lies in any box containing its own (`_sub`) and its bits there
(`_enc`). Lake does not track these files: after editing one, touch the `.lean` that loads it.
-/

/-- Board certificates: how patterns lie in a board and how their bits are encoded. -/
register_simp_attr bitcert

/-- Layouts: the definitions and box facts of placed pieces, unfolded to numbers. -/
register_simp_attr layout

/-- The values of named constants (`Kit.period`, the frame's numbers, …), unfolded before
    arithmetic. -/
register_simp_attr consts
/-- Ports, latencies and envelopes of gates composed with `EGate`, unfolded down to
    numerals so that each side condition is a small closed fact. -/
register_simp_attr envelope
/-- The ports of gates composed with `EGate`, unfolded to numerals. -/
register_simp_attr ports

namespace BitsFile

open Lean Elab Command

/-- The contents of a tile file. -/
structure TileData where
  xMin : Int
  xMax : Int
  yMin : Int
  yMax : Int
  bits : Nat

/-- Split a text into its whitespace-separated words. -/
def words (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  for c in s.toList do
    if c.isWhitespace then
      if !cur.isEmpty then
        out := out.push cur
        cur := ""
    else
      cur := cur.push c
  if !cur.isEmpty then out := out.push cur
  return out.toList

/-- The keys of a tile. -/
def keys : List String := ["xMin", "xMax", "yMin", "yMax", "bits"]

/-- Read a tile file: the pairs `xMin`, `xMax`, `yMin`, `yMax`, `bits`, each exactly once. -/
def parse (s : String) : Except String TileData := do
  let rec pairs : List String → Except String (List (String × String))
    | [] => pure []
    | [k] => throw s!"key '{k}' has no value"
    | k :: v :: rest => return (k, v) :: (← pairs rest)
  let ps ← pairs (words s)
  for (k, _) in ps do
    unless keys.contains k do
      throw s!"unknown key '{k}'"
  let get (k : String) : Except String String :=
    match ps.filter (·.1 == k) with
    | [(_, v)] => pure v
    | [] => throw s!"missing key '{k}'"
    | _ => throw s!"key '{k}' given more than once"
  let int (k : String) : Except String Int := do
    let v ← get k
    match v.toInt? with
    | some i => pure i
    | none => throw s!"'{k}' is not an integer: {v}"
  let bitsStr ← get "bits"
  let some bits := bitsStr.toNat? | throw s!"'bits' is not a decimal numeral"
  let d : TileData := ⟨← int "xMin", ← int "xMax", ← int "yMin", ← int "yMax", bits⟩
  unless d.xMin ≤ d.xMax ∧ d.yMin ≤ d.yMax do throw "the box is empty"
  let cells := (d.xMax - d.xMin + 1).toNat * (d.yMax - d.yMin + 1).toNat
  unless d.bits < 2 ^ cells do throw s!"'bits' does not fit in the box's {cells} cells"
  return d

/-- A doc comment with the given text. -/
def docOf (text : String) : TSyntax ``Lean.Parser.Command.docComment :=
  ⟨mkNode ``Lean.Parser.Command.docComment #[mkAtom "/--", mkAtom (text ++ " -/")]⟩

/-- The text of tile `name` in a file: the line starting with `name` if the file has named
lines, else the whole file. -/
def select (name : String) (s : String) : Except String String := do
  let lines := (s.splitOn "\n").filter fun l => !(words l).isEmpty
  let named := lines.filter fun l => !keys.contains ((words l).headD "")
  if named.isEmpty then return s
  match named.filter fun l => (words l).headD "" == name with
  | [l] => return " ".intercalate ((words l).drop 1)
  | [] => throw s!"no line for tile '{name}'"
  | _ => throw s!"several lines for tile '{name}'"

/-- An integer as a term. -/
def intTerm (i : Int) : CommandElabM Term :=
  if i < 0 then `(- $(Syntax.mkNumLit (toString i.natAbs))) else
    pure (Syntax.mkNumLit (toString i.natAbs))

/-- `tile_file name "path"`: define `name_box`, `name_bits` and `name` from the tile file
at `path`, relative to this source file, and, once `BitCert` is imported, the placement
lemmas `name_enc` and `name_sub`. -/
syntax (name := tileFileCmd) (docComment)? "tile_file " ident str : command

set_option hygiene false in
@[command_elab tileFileCmd] def elabTileFile : CommandElab := fun stx => do
  let doc? : Option (TSyntax ``Lean.Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let id : Ident := ⟨stx[2]⟩
  let some path := stx[3].isStrLit? | throwUnsupportedSyntax
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := dir / path
  let s ← liftTermElabM do
    try IO.FS.readFile file
    catch e => throwError m!"tile_file: cannot read {file}: {e.toMessageData}"
  let d ← match select (id.getId.toString) s >>= parse with
    | .ok d => pure d
    | .error e => throwError "tile_file: {file}: {e}"
  let box := mkIdent (id.getId.appendAfter "_box")
  let bits := mkIdent (id.getId.appendAfter "_bits")
  let boxDoc := docOf s!"Box of the tile `{id.getId}`, from `{path}`."
  let bitsDoc := docOf
    s!"Bits of the tile `{id.getId}`, from `{path}`: bit `r * cols + c` is cell `(xMin + r, yMin + c)`."
  elabCommand (← `($boxDoc:docComment def $box : BoundingBox :=
    ⟨$(← intTerm d.xMin), $(← intTerm d.xMax), $(← intTerm d.yMin), $(← intTerm d.yMax)⟩))
  elabCommand (← `($bitsDoc:docComment def $bits : BitVec (BoundingBox.rows ($box) * BoundingBox.cols ($box)) :=
    $(Syntax.mkNumLit (toString d.bits))))
  elabCommand (← `($[$doc?:docComment]? def $id : GameState := bitvecToFinset ($box) ($bits)))
  -- With `BitCert` in scope, also the placement facts of the simp set `bitcert`.
  unless (← getEnv).contains `BitCert.tile_in do return
  let enc := mkIdent (id.getId.appendAfter "_enc")
  let sub := mkIdent (id.getId.appendAfter "_sub")
  elabCommand (← `(@[bitcert] theorem $enc (b : BoundingBox) (h : BitCert.Inside $box b) :
    finsetToBitVec $id b = BitVec.ofNat _ (BitCert.place $box b ($bits).toNat) :=
      BitCert.finsetToBitVec_tile _ _ _ h (by decide)))
  elabCommand (← `(@[bitcert] theorem $sub (b : BoundingBox) (h : BitCert.Inside $box b) :
    (∀ p ∈ $id, b.contains p = true) ↔ True := iff_true_intro (BitCert.tile_in _ _ _ h)))

end BitsFile
