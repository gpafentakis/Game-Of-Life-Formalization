import GameOfLifeFormalization.Hardware.Bend

/-!
# Routes: placed turn tiles under one certificate

A *route* is a first gate and steps (a delayed, rotated, translated turn, or a ray), joined by `seq`
with wires of `M` periods. `Route.build` checks every `seq` and returns `none` on failure, so
`(build g ss).isSome` is the route's decidable certificate. What the composite is (input, identity
function, period, summed latency) is proved once by induction. The turns are the kit turn in the
zone feed's orientations, delayed by multiples of 4.
-/

set_option linter.unusedSimpArgs false

namespace Route

/-- The east-to-north turn, delayed by `4a` generations (`a ≤ 17`). The input
    corridor stays clear of the tile body up to `a + 1 = 18` periods. -/
def enDelaySpec (a : ℕ) (ha : a ≤ 17) : enTile.DelaySpec (4 * a) :=
  .one (a + 1) (by omega) (by rw [enTile_shape.1, enTile_shape.2.2.1]; layout_close)
    (by rw [enTile_shape.2.1, enTile_shape.2.2.1]; layout_close)

/-- The east-to-north turn with delay `4 min(a, 17)`. -/
def enD (a : ℕ) : LGate 1 1 := enTile.delay (4 * min a 17) (enDelaySpec _ (min_le_right a 17))

/-- The east-to-south turn of the reflected family, delay `2 + 4 min(a, 14)`. -/
def esDc (a : ℕ) : LGate 1 1 := esD (min a 14) (min_le_right a 14)

/-- The eight turns, named by their input and output headings: the left turns
    are rotations of `enD`, the right turns rotations of `esDc`. -/
inductive Turn
  | EN | NW | WS | SE | ES | NE | WN | SW
  deriving DecidableEq, Repr

/-- A turn with delay parameter `a`. -/
def Turn.gate : Turn → ℕ → LGate 1 1
  | .EN, a => enD a
  | .NW, a => (enD a).rotate
  | .WS, a => (enD a).rotate.rotate
  | .SE, a => (enD a).rotate.rotate.rotate
  | .ES, a => esDc a
  | .NE, a => (esDc a).rotate
  | .WN, a => (esDc a).rotate.rotate
  | .SW, a => (esDc a).rotate.rotate.rotate

@[simp] lemma Turn.gate_fn (t : Turn) (a : ℕ) : (t.gate a).fn = id := by cases t <;> rfl

@[simp] lemma Turn.gate_period (t : Turn) (a : ℕ) : (t.gate a).period = Kit.period := by
  cases t <;> rfl

@[simp] lemma Turn.gate_latency (t : Turn) (a : ℕ) : (t.gate a).latency = Kit.latency := by
  cases t <;> rfl

end Route
