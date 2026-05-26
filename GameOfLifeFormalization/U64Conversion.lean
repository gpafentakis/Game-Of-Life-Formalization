import GameOfLifeFormalization.Basic
import Mathlib
-- ============================================================
-- UInt64 bit-access layer (everything routes through Nat.testBit)
-- ============================================================

def UInt64.testBit (a : UInt64) (i : ℕ) : Bool := a.toNat.testBit i

lemma UInt64.testBit_and (a b : UInt64) (i : ℕ) :
    (a &&& b).testBit i = (a.testBit i && b.testBit i) := by
  simp only [UInt64.testBit, UInt64.toNat_and, Nat.testBit_and]

lemma UInt64.testBit_xor (a b : UInt64) (i : ℕ) :
    (a ^^^ b).testBit i = (a.testBit i ^^ b.testBit i) := by
  simp only [UInt64.testBit, UInt64.toNat_xor, Nat.testBit_xor]

lemma UInt64.testBit_or (a b : UInt64) (i : ℕ) :
    (a ||| b).testBit i = (a.testBit i || b.testBit i) := by
  simp only [UInt64.testBit, UInt64.toNat_or, Nat.testBit_or]

lemma UInt64.testBit_shiftRight (a : UInt64) (n : UInt64) (i : ℕ) :
    (a >>> n).testBit i = a.testBit (i + n.toNat % 64) := by
  simp [UInt64.testBit, UInt64.toNat_shiftRight, Nat.testBit_shiftRight,Nat.add_comm]

lemma UInt64.testBit_shiftLeft (a : UInt64) (n : UInt64) (i : ℕ) :
    (a <<< n).testBit i =
      (decide (i < 64) && decide (n.toNat % 64 ≤ i)
        && a.testBit (i - n.toNat % 64)) := by
  simp only [UInt64.testBit, UInt64.toNat_shiftLeft,
             Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h1 : i < 64 <;> by_cases h2 : (n.toNat % 64) ≤ i <;>
    simp_all ; omega

lemma UInt64.ext_testBit (a b : UInt64)
    (h : ∀ i, a.testBit i = b.testBit i) : a = b :=
  UInt64.toNat_inj.mp (Nat.eq_of_testBit_eq h)
-- ============================================================
-- PackedGrid: a bit-packed finite grid for fast computation
-- ============================================================

/-- A W×H grid of cells, bit-packed into UInt64 words.
    Row `y` occupies `wordsPerRow` consecutive words; cell (x,y) is
    bit `x % 64` of word `y * wordsPerRow + x / 64`. -/
structure PackedGrid where
  W : ℕ
  H : ℕ
  words : Array UInt64
deriving Repr

namespace PackedGrid

/-- Words needed per row. -/
def wordsPerRow (W : ℕ) : ℕ := (W + 63) / 64

/-- Read cell (x,y). Out-of-range coordinates and missing words read as
    dead — this gives a free dead border. -/
def getCell (g : PackedGrid) (x y : ℕ) : Bool :=
  if x < g.W ∧ y < g.H then
    let wordIdx := y * wordsPerRow g.W + x / 64
    match g.words[wordIdx]? with
    | some w => w.testBit (x % 64)
    | none   => false
  else
    false

/-- An all-dead grid of the given dimensions. -/
def empty (W H : ℕ) : PackedGrid :=
  { W := W, H := H,
    words := Array.replicate (wordsPerRow W * H) 0 }

@[simp] lemma getCell_empty (W H x y : ℕ) :
    (empty W H).getCell x y = false := by
  simp [getCell, empty, Array.getElem?_replicate, UInt64.testBit]
  aesop

-- ============================================================
-- encode / decode : GameState ⇄ PackedGrid over a BoundingBox
-- ============================================================

/-- Grid dimensions for a box, with a 1-cell dead border on each side. -/
def boxGridW (b : BoundingBox) : ℕ := (b.xMax - b.xMin + 1 + 2).toNat
def boxGridH (b : BoundingBox) : ℕ := (b.yMax - b.yMin + 1 + 2).toNat

/-- Plane coordinate (i,j) ↦ grid-local (x,y): shift by box origin,
    then +1 for the dead border. -/
def toLocal (b : BoundingBox) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 - b.xMin + 1, p.2 - b.yMin + 1)

/-- Grid-local (x,y) ↦ plane coordinate. Inverse of toLocal. -/
def fromLocal (b : BoundingBox) (x y : ℕ) : ℤ × ℤ :=
  (b.xMin - 1 + x, b.yMin - 1 + y)

/-- Encode a GameState into a PackedGrid over box `b`.
    Cell (x,y) is live iff the corresponding plane cell is in `s`. -/
def encode (s : GameState) (b : BoundingBox) : PackedGrid :=
  let W := boxGridW b
  let H := boxGridH b
  let wpr := PackedGrid.wordsPerRow W
  { W := W, H := H,
    words := (Array.range (wpr * H)).map (fun wordIdx =>
      let y := wordIdx / wpr
      let baseX := 64 * (wordIdx % wpr)
      (List.range 64).foldl (fun acc k =>
        if fromLocal b (baseX + k) y ∈ s then
          acc ||| ((1 : UInt64) <<< (UInt64.ofNat k))
        else acc) (0 : UInt64)) }
/-- Decode a PackedGrid back to a GameState over box `b`. -/
def decode (g : PackedGrid) (b : BoundingBox) : GameState :=
  ((Finset.range g.W) ×ˢ (Finset.range g.H)).filter
    (fun p => g.getCell p.1 p.2)
    |>.image (fun p => fromLocal b p.1 p.2)
end PackedGrid
def shiftN (words : Array UInt64) (wpr : ℕ) : Array UInt64 :=
  Array.range words.size |>.map (fun i =>
    if i + wpr < words.size then words[i + wpr]! else 0)

def shiftS (words : Array UInt64) (wpr : ℕ) : Array UInt64 :=
  Array.range words.size |>.map (fun i =>
    if wpr ≤ i then words[i - wpr]! else 0)

def shiftE (words : Array UInt64) (wpr : ℕ) (W : ℕ) : Array UInt64 :=
  let lastWordBits := W % 64  -- bits used in the last word of each row
  let mask : UInt64 := if lastWordBits == 0 then 0xFFFFFFFFFFFFFFFF
                       else (1 <<< UInt64.ofNat lastWordBits) - 1
  Array.range words.size |>.map (fun i =>
    let wordInRow := i % wpr
    let w := words[i]!
    -- shift right by 1 within word (E = +j = higher bit index)
    let shifted := w >>> 1
    -- carry in from previous word in same row
    let carry := if wordInRow > 0 then
                   (words[i - 1]! &&& 1) <<< 63
                 else 0
    -- mask last word of row
    let result := shifted ||| carry
    if wordInRow == wpr - 1 then result &&& mask else result)

def shiftW (words : Array UInt64) (wpr : ℕ) : Array UInt64 :=
  Array.range words.size |>.map (fun i =>
    let wordInRow := i % wpr
    let w := words[i]!
    -- shift left by 1 within word
    let shifted := w <<< 1
    -- carry in from next word in same row
    let carry := if wordInRow + 1 < wpr then
                   words[i + 1]! >>> 63
                 else 0
    shifted ||| carry)
structure NeighborPlanes where
  n : Array UInt64  -- north
  s  : Array UInt64  -- south
  e  : Array UInt64  -- east
  w  : Array UInt64  -- west
  ne : Array UInt64
  nw : Array UInt64
  se : Array UInt64
  sw : Array UInt64

-- 4-bit count planes
structure CountPlanes where
  c0 : Array UInt64  -- bit 0 of count
  c1 : Array UInt64  -- bit 1 of count
  c2 : Array UInt64  -- bit 2 of count
  c3 : Array UInt64  -- bit 3 of count
def neighborPlanes (g : PackedGrid) : NeighborPlanes :=
  let wpr := PackedGrid.wordsPerRow g.W
  let n  := shiftN g.words wpr
  let s  := shiftS g.words wpr
  let e  := shiftE g.words wpr g.W
  let w  := shiftW g.words wpr
  { n  := n
    s  := s
    e  := e
    w  := w
    ne := shiftN e wpr
    nw := shiftN w wpr
    se := shiftS e wpr
    sw := shiftS w wpr }
