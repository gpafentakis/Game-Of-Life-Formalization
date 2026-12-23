import GameOfLifeFormalization.Hardware.Bend

/-!
# The eight turns

The kit turn in its eight orientations, named by input and output heading (`Turn`), each delayed by
any `k < 60` generations (`Turn.gate`): the left turns are quarter turns of `enD k`, the right turns
of its mirror image `esDc k`. Every turn is the identity on its signal and takes `turnLatency`.
-/

set_option linter.unusedSimpArgs false

namespace Route

/-- The east-to-north turn, delayed by `k < 60` generations. Its lanes stay clear of its bodies
    for the `⌈k/4⌉ ≤ 15` periods the delay takes. -/
def enDelaySpec (k : ℕ) (hk : k < 60) : enTile.DelaySpec k :=
  .one ((k + 3) / 4) (by omega) (by rw [enTile_shape.1, enTile_shape.2.2.1]; layout_close)
    (by rw [enTile_shape.2.1, enTile_shape.2.2.1]; layout_close)

/-- The east-to-north turn with delay `min k 59`. -/
def enD (k : ℕ) : LGate 1 1 := enTile.delay (min k 59) (enDelaySpec _ (by omega))

/-- The east-to-south turn with delay `2 + min k 59`. -/
def esDc (k : ℕ) : LGate 1 1 := esTile.delay (2 + min k 59) (esDelaySpec _ (by omega))

/-- The eight turns, named by their input and output headings: the left turns
    are rotations of `enD`, the right turns rotations of `esDc`. -/
inductive Turn
  | EN | NW | WS | SE | ES | NE | WN | SW
  deriving DecidableEq, Repr

/-- A turn with delay parameter `k` (generations). -/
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

@[simp] lemma Turn.gate_latency (t : Turn) (a : ℕ) : (t.gate a).latency = turnLatency := by
  cases t <;> rfl

end Route
