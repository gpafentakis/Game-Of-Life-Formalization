import GameOfLifeFormalization.Hardware.Basis

/-!
# Fork and turn tiles

The fork body `fork-e-en` (east in, east and north out; certified here, made a gate in
`KitTiles.forkLGate`), and `turnGate : LGate 1 1`, the fork with the eater on its through output
(east in, north out, two generations into the period); `crossFn` is the truth table of two
crossing lanes.
-/

/-- The fork tile body, decoded from `fork-e-en.rle`
    (stored as a bit board on its box). The tile-corner cell `(0,0)` and the input-port
    marker `(71,0),(73,0),(74,1)` are removed. -/
tile_file forkBody "bits/forkBody.txt"

def forkE : Port := ⟨.east, (71, 0), 0⟩
/-- East copy, 420 generations later. -/
def forkOutE : Port := ⟨.east, (71, 210), 0⟩
/-- North copy, 420 generations later (two generations into its period). -/
def forkOutN : Port := ⟨.north, (-15, 71), 2⟩

def forkBoard : BoundingBox := tileBoard forkBody_box [forkE, forkOutE, forkOutN]
def forkTight : BoundingBox := ⟨15, 148, 2, 103⟩

theorem forkBody_cert :
    step^[Kit.period] forkBody = forkBody ∧ ∀ k, ∀ p ∈ step^[k] forkBody, ∃ c ∈ [forkTight], InBox c p :=
  body_cert _ forkBoard _ Kit.period
    (by simp (disch := decide) only [bitcert]; decide +kernel)

def forkFn : BFun 1 2 := fun x => ![x 0, x 0]

/-! **The turn is a fork with an eater on its through output.** The eater (`Basis.eater`) sits
on the fork's east lane, so only the north copy leaves: 420 generations after the ship comes in,
two generations into its period. -/

/-- The turn's body: the fork and the eater. -/
def turnBody : GameState := forkBody ∪ eater
def turnBoard : BoundingBox := tileBoard (forkBody_box.union eater_box) [forkE, forkOutN]
/-- The idle body stays in two boxes, which leave the input lane clear: the fork's part above
    row 79 with the eater, and its part below, which reaches back under the lane. -/
def turnTight : List BoundingBox := [⟨15, 78, 53, 109⟩, ⟨79, 148, 2, 94⟩]

/-- The latency of a turn: seven periods. -/
@[consts] def turnLatency : ℕ := 420

theorem turnBody_cert :
    step^[Kit.period] turnBody = turnBody ∧ ∀ k, ∀ p ∈ step^[k] turnBody, ∃ c ∈ turnTight, InBox c p :=
  body_cert _ turnBoard _ Kit.period
    (by simp (disch := decide) only [turnBody, bitcert]; decide +kernel)

theorem turn_run (x : Fin 1 → Bool) :
    StaysIn (signals ![forkE] x ∪ turnBody) [turnBoard] turnLatency ∧
    step^[turnLatency] (signals ![forkE] x ∪ turnBody) = turnBody ∪ signals ![forkOutN] (id x) := by
  rcases fin1_vec_cases x with rfl | rfl <;>
    exact certifyBV _ turnBoard turnLatency _
      (by simp (disch := decide) only [turnBody, bitcert]; decide +kernel)

/-- A lane turning from east to north (identity on its signal). -/
def turnGate : LGate 1 1 :=
  .certTile turnBody ![forkE] ![forkOutN] id turnLatency turnBoard turnTight turnBody_cert turn_run

def crossFn : BFun 2 2 := fun x => ![x 1, x 0]
