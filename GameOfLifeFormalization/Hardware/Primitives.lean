import GameOfLifeFormalization.Hardware.Basis

/-!
# Sink, fork and turn tiles

`sinkGate : LGate 1 0` (the AND tile eating a lone east ship), the fork body `fork-e-en` (east in,
east and north out; certified here, made a gate in `KitTiles.forkLGate`), and `turnGate : LGate 1 1`
(`TurnGate` of `BoxConfinement`, east in, north out). `LGate.certTile` makes a gate from a periodic
body and one board certificate per input; `crossFn` is the truth table of two crossing lanes.
-/

lemma fin1_vec_cases (x : Fin 1 → Bool) : x = ![false] ∨ x = ![true] := by
  have h : x = ![x 0] := by funext i; fin_cases i; rfl
  rw [h]; cases x 0 <;> simp

/-- An eater for east-bound ships. -/
def sinkGate : LGate 1 0 where
  body       := andBody
  inp        := ![andE]
  out        := Fin.elim0
  fn         := fun _ => ![]
  latency    := Kit.latency
  period     := Kit.period
  period_pos := by norm_num
  tight      := [andTight]
  procs      := [andBoard]
  body_periodic := andBody_cert.1
  body_tight k p hp := ⟨_, List.mem_singleton_self _, andBody_cert.2 k p hp⟩
  proc x := by
    rcases fin1_vec_cases x with rfl | rfl
    · have h := and_00.1
      simp only [signals_one, signals_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        if_false, Bool.false_eq_true] at h ⊢
      exact h
    · have h := and_10.1
      simp only [signals_one, signals_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        if_true, if_false, Bool.false_eq_true] at h ⊢
      simpa using h
  run x := by
    rw [signals_zero]
    rcases fin1_vec_cases x with rfl | rfl
    · have h := and_00.2
      simp only [signals_one, signals_two, andFn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Bool.and_false, if_false, Bool.false_eq_true] at h ⊢
      simpa only [Finset.empty_union, Finset.union_empty] using h
    · have h := and_10.2
      simp only [signals_one, signals_two, andFn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Bool.and_false, if_true, if_false, Bool.false_eq_true] at h ⊢
      simpa only [Finset.empty_union, Finset.union_empty] using h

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
    step^[Kit.period] forkBody = forkBody ∧ ∀ k, ∀ p ∈ step^[k] forkBody, InBox forkTight p :=
  body_cert _ forkBoard _ Kit.period
    (by simp (disch := decide) only [bitcert]; decide +kernel)

def forkFn : BFun 1 2 := fun x => ![x 0, x 0]

def turnE : Port := ⟨.east, (71, 0), 0⟩
def turnOutN : Port := ⟨.north, (11, 71), 0⟩

def turnBoard : BoundingBox := tileBoard TurnGate_box [turnE, turnOutN]
def turnTight : BoundingBox := TurnGate_box

theorem turnBody_cert :
    step^[Kit.period] TurnGate = TurnGate ∧ ∀ k, ∀ p ∈ step^[k] TurnGate, InBox turnTight p :=
  body_cert _ turnBoard _ Kit.period
    (by simp (disch := decide) only [bitcert]; decide +kernel)

theorem turn_run (x : Fin 1 → Bool) :
    StaysIn (signals ![turnE] x ∪ TurnGate) [turnBoard] Kit.latency ∧
    step^[Kit.latency] (signals ![turnE] x ∪ TurnGate) = TurnGate ∪ signals ![turnOutN] (id x) := by
  rcases fin1_vec_cases x with rfl | rfl <;>
    exact certifyBV _ turnBoard Kit.latency _ (by simp (disch := decide) only [bitcert]; decide +kernel)

/-- **A certified tile**: a body repeating every period inside `tight`, and a certified board run
    for every input. -/
def LGate.certTile {n m : ℕ} (body : GameState) (inp : Fin n → Port) (out : Fin m → Port)
    (fn : BFun n m) (L : ℕ) (board tight : BoundingBox)
    (hb : step^[Kit.period] body = body ∧ ∀ k, ∀ p ∈ step^[k] body, InBox tight p)
    (hr : ∀ x, StaysIn (signals inp x ∪ body) [board] L ∧
      step^[L] (signals inp x ∪ body) = body ∪ signals out (fn x)) : LGate n m where
  body       := body
  inp        := inp
  out        := out
  fn         := fn
  latency    := L
  period     := Kit.period
  period_pos := by norm_num
  tight      := [tight]
  procs      := [board]
  body_periodic := hb.1
  body_tight k p hp := ⟨_, List.mem_singleton_self _, hb.2 k p hp⟩
  proc x := (hr x).1
  run x := (hr x).2

/-- A lane turning from east to north (identity on its signal). -/
def turnGate : LGate 1 1 :=
  .certTile TurnGate ![turnE] ![turnOutN] id Kit.latency turnBoard turnTight turnBody_cert turn_run

def crossFn : BFun 2 2 := fun x => ![x 1, x 0]
