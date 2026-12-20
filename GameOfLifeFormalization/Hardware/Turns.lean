import GameOfLifeFormalization.Hardware.Chain
import GameOfLifeFormalization.Hardware.Route
import GameOfLifeFormalization.Hardware.Symm

/-!
# All eight turns as pieces, with a delay

Routes are rigid mod 30 cells; a turn delayed by `4a` moves both ports `a` periods on, which shifts
the residues. `turnA t a` is `Turn.gate t a` as a `Piece` with one body and one work box for all `a
< 15` (`turnT`, `turnP`) and ports `turnIn t`, `turnOut t` advanced by `a` (`turnA_inp`,
`turnA_out`). Only `EN` and `ES` are checked (`decide +kernel` per delay); the others are quarter
turns (`Turn.gate_rotN`) and follow by transport (`Symm.lean`).
-/

namespace LGate

open Route

namespace Piece

/-- The base turn of `t`'s family: `EN` for the left turns, `ES` for the right turns. -/
def _root_.Route.Turn.base : Turn → Turn
  | .EN | .NW | .WS | .SE => .EN
  | .ES | .NE | .WN | .SW => .ES

/-- How many quarter turns take the base turn to `t`. -/
def _root_.Route.Turn.rot : Turn → ℕ
  | .EN | .ES => 0
  | .NW | .NE => 1
  | .WS | .WN => 2
  | .SE | .SW => 3

/-! The two base turns' bodies, work, input and output at delay 0; every other turn's are these
turned `t.rot` quarter turns (`turnT` …). -/

def baseT : Turn → BoundingBox | .EN => ⟨36, 147, 47, 138⟩ | _ => ⟨-147, -36, 47, 138⟩
def baseP : Turn → BoundingBox | .EN => ⟨-32, 150, -3, 141⟩ | _ => ⟨-150, 29, -3, 141⟩
def baseIn : Turn → Port | .EN => ⟨.east, (71, 0), 0⟩ | _ => ⟨.east, (-75, 1), 0⟩
def baseOut : Turn → Port | .EN => ⟨.north, (11, 71), 0⟩ | _ => ⟨.south, (-10, 75), 0⟩

/-- Where the bodies of turn `t` lie, for every delay `a < 15`. -/
def turnT (t : Turn) : BoundingBox := (baseT t.base).rotN t.rot
/-- Where turn `t` works, for every delay `a < 15`. -/
def turnP (t : Turn) : BoundingBox := (baseP t.base).rotN t.rot
/-- The input of turn `t` at delay 0. -/
def turnIn (t : Turn) : Port := (baseIn t.base).rotN t.rot
/-- The output of turn `t` at delay 0. -/
def turnOut (t : Turn) : Port := (baseOut t.base).rotN t.rot

@[layout] lemma _root_.BoundingBox.rotN_zero (b : BoundingBox) : b.rotN 0 = b := rfl
@[layout] lemma _root_.Port.rotN_zero (p : Port) : p.rotN 0 = p := rfl

attribute [layout] Route.Turn.base Route.Turn.rot baseT baseP baseIn baseOut BoundingBox.rotN_succ
  Port.rotN_succ turnT turnP turnIn turnOut BoundingBox.rotate90 Port.rotate rot90 Direction.ccw

/-- **Every turn is a quarter turn of its base.** -/
lemma _root_.Route.Turn.gate_rotN (t : Turn) (a : ℕ) : t.gate a = (t.base.gate a).rotN t.rot := by
  cases t <;> rfl

/-- **The certificate of the turns**: the two base turns, every delay `a < 15`. -/
lemma turnA_base (t : Turn) (ht : t.base = t) : ∀ a < Kit.ships,
    Covered (t.gate a).tight [turnT t] ∧ Covered (t.gate a).procs [turnP t] ∧
    (t.gate a).inp 0 = (turnIn t).advance a ∧ (t.gate a).out 0 = (turnOut t).advance a := by
  cases t <;> first | (simp only [Turn.base] at ht; done) | (clear ht; decide +kernel)

lemma turnA_cov (t : Turn) : ∀ a < Kit.ships,
    Covered (t.gate a).tight [turnT t] ∧ Covered (t.gate a).procs [turnP t] := by
  intro a ha
  obtain ⟨hT, hP, -, -⟩ := turnA_base t.base (by cases t <;> rfl) a ha
  rw [Turn.gate_rotN, LGate.rotN_tight, LGate.rotN_procs]
  cases t <;> exact ⟨Covered.rotN _ hT, Covered.rotN _ hP⟩

lemma turnA_ports (t : Turn) : ∀ a < Kit.ships,
    (t.gate a).inp 0 = (turnIn t).advance a ∧ (t.gate a).out 0 = (turnOut t).advance a := by
  intro a ha
  obtain ⟨-, -, hi, ho⟩ := turnA_base t.base (by cases t <;> rfl) a ha
  rw [Turn.gate_rotN, LGate.rotN_inp, LGate.rotN_out, hi, ho, Port.advance_rotN, Port.advance_rotN]
  cases t <;> exact ⟨rfl, rfl⟩

/-- **Turn `t` with delay parameter `a`** as a piece. -/
def turnA (t : Turn) (a : ℕ) (ha : a < Kit.ships) : Piece where
  g := t.gate a
  T := [turnT t]
  P := [turnP t]
  hT := (turnA_cov t a ha).1
  hP := (turnA_cov t a ha).2
  hper := by rw [Turn.gate_period]
  hlat := by rw [Turn.gate_latency]; norm_num
  hfn := Turn.gate_fn t a

lemma turnA_inp (t : Turn) (a : ℕ) (ha : a < Kit.ships) :
    (turnA t a ha).g.inp 0 = (turnIn t).advance a := (turnA_ports t a ha).1
lemma turnA_out (t : Turn) (a : ℕ) (ha : a < Kit.ships) :
    (turnA t a ha).g.out 0 = (turnOut t).advance a := (turnA_ports t a ha).2
@[simp] lemma turnA_latency (t : Turn) (a : ℕ) (ha : a < Kit.ships) : (turnA t a ha).g.latency = Kit.latency :=
  Turn.gate_latency t a
@[simp] lemma turnA_T (t : Turn) (a : ℕ) (ha : a < Kit.ships) : (turnA t a ha).T = [turnT t] := rfl
@[simp] lemma turnA_P (t : Turn) (a : ℕ) (ha : a < Kit.ships) : (turnA t a ha).P = [turnP t] := rfl

end Piece

end LGate
