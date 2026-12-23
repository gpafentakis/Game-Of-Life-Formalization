import GameOfLifeFormalization.Hardware.Chain
import GameOfLifeFormalization.Hardware.Route
import GameOfLifeFormalization.Hardware.Symm

/-!
# All eight turns as pieces, with a delay

Routes are rigid mod 30 cells; a turn delayed by `k` generations moves both ports `k` generations
on, which shifts the residues and the lag. `turnA t k` is `Turn.gate t k` as a `Piece` with the
same bodies and work boxes for all `k < 60` (`turnT`, `turnP`) and ports `turnIn t`, `turnOut t`
moved `k` generations on (`turnA_inp`, `turnA_out`). At `k = 0` every turn takes lag 0 to lag 2.
Only `EN` and `ES` are checked (`decide +kernel` per delay); the others are quarter turns
(`Turn.gate_rotN`) and follow by transport (`Symm.lean`).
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
turned `t.rot` quarter turns (`turnT` …). The work holds the run's board and the output lane for
the longest delay. -/

def baseT : Turn → List BoundingBox
  | .EN => [⟨15, 78, 53, 109⟩, ⟨79, 148, 2, 94⟩]
  | _ => [⟨-78, -15, 53, 109⟩, ⟨-148, -79, 2, 94⟩]
def baseP : Turn → List BoundingBox
  | .EN => [⟨-23, 151, -3, 112⟩, ⟨-56, -15, 70, 75⟩]
  | _ => [⟨-151, 23, -3, 112⟩, ⟨16, 55, 71, 76⟩]
def baseIn : Turn → Port | .EN => ⟨.east, (71, 0), 0⟩ | _ => ⟨.east, (-75, 1), 0⟩
def baseOut : Turn → Port | .EN => ⟨.north, (-15, 71), 2⟩ | _ => ⟨.south, (16, 75), 2⟩

/-- Where the bodies of turn `t` lie, for every delay `k < 60`. -/
def turnT (t : Turn) : List BoundingBox := (baseT t.base).map (·.rotN t.rot)
/-- Where turn `t` works, for every delay `k < 60`. -/
def turnP (t : Turn) : List BoundingBox := (baseP t.base).map (·.rotN t.rot)
/-- The input of turn `t` at delay 0. -/
def turnIn (t : Turn) : Port := (baseIn t.base).rotN t.rot
/-- The output of turn `t` at delay 0. -/
def turnOut (t : Turn) : Port := (baseOut t.base).rotN t.rot

@[layout] lemma _root_.BoundingBox.rotN_zero (b : BoundingBox) : b.rotN 0 = b := rfl
@[layout] lemma _root_.Port.rotN_zero (p : Port) : p.rotN 0 = p := rfl

attribute [layout] Route.Turn.base Route.Turn.rot baseT baseP baseIn baseOut BoundingBox.rotN_succ
  Port.rotN_succ turnT turnP turnIn turnOut BoundingBox.rotate90 Port.rotate rot90 Direction.ccw

/-- **Every turn is a quarter turn of its base.** -/
lemma _root_.Route.Turn.gate_rotN (t : Turn) (k : ℕ) : t.gate k = (t.base.gate k).rotN t.rot := by
  cases t <;> rfl

/-- **The certificate of the turns**: the two base turns, every delay `k < 60`. -/
lemma turnA_base (t : Turn) (ht : t.base = t) : ∀ k < Kit.period,
    Covered (t.gate k).tight (baseT t) ∧ Covered (t.gate k).procs (baseP t) ∧
    (t.gate k).inp 0 = (baseIn t).later k ∧ (t.gate k).out 0 = (baseOut t).later k := by
  cases t <;> first | exact absurd ht (by decide) | (clear ht; decide +kernel)

lemma turnA_cov (t : Turn) : ∀ k < Kit.period,
    Covered (t.gate k).tight (turnT t) ∧ Covered (t.gate k).procs (turnP t) := by
  intro k hk
  obtain ⟨hT, hP, -, -⟩ := turnA_base t.base (by cases t <;> rfl) k hk
  rw [Turn.gate_rotN, LGate.rotN_tight, LGate.rotN_procs]
  exact ⟨Covered.rotN _ hT, Covered.rotN _ hP⟩

lemma turnA_ports (t : Turn) : ∀ k < Kit.period,
    (t.gate k).inp 0 = (turnIn t).later k ∧ (t.gate k).out 0 = (turnOut t).later k := by
  intro k hk
  obtain ⟨-, -, hi, ho⟩ := turnA_base t.base (by cases t <;> rfl) k hk
  rw [Turn.gate_rotN, LGate.rotN_inp, LGate.rotN_out, hi, ho, Port.later_rotN, Port.later_rotN]
  exact ⟨rfl, rfl⟩

/-- **Turn `t` with delay `k`** as a piece. -/
def turnA (t : Turn) (k : ℕ) (hk : k < Kit.period) : Piece where
  g := t.gate k
  T := turnT t
  P := turnP t
  hT := (turnA_cov t k hk).1
  hP := (turnA_cov t k hk).2
  hper := by rw [Turn.gate_period]
  hlat := by rw [Turn.gate_latency]; decide
  hfn := Turn.gate_fn t k

lemma turnA_inp (t : Turn) (k : ℕ) (hk : k < Kit.period) :
    (turnA t k hk).g.inp 0 = (turnIn t).later k := (turnA_ports t k hk).1
lemma turnA_out (t : Turn) (k : ℕ) (hk : k < Kit.period) :
    (turnA t k hk).g.out 0 = (turnOut t).later k := (turnA_ports t k hk).2
@[simp] lemma turnA_latency (t : Turn) (k : ℕ) (hk : k < Kit.period) :
    (turnA t k hk).g.latency = turnLatency := Turn.gate_latency t k
@[simp] lemma turnA_T (t : Turn) (k : ℕ) (hk : k < Kit.period) : (turnA t k hk).T = turnT t := rfl
@[simp] lemma turnA_P (t : Turn) (k : ℕ) (hk : k < Kit.period) : (turnA t k hk).P = turnP t := rfl

end Piece

end LGate
