import GameOfLifeFormalization.Hardware.Frame
import GameOfLifeFormalization.Hardware.Polyline

/-!
# The answer routes

Zone `z` sends its answer east from `(zoneRow + zoneOutRow + zonePitch z, xo + Lg + zoneReach +
zoneOutCol)` at lag 2 (`Probe.probe`); the controller reads it on lane `2 − z`, row `ρ = 408 (2 −
z)`, column 0. The route (built at lag 0, delayed by 2) is a polyline (`legs`): a ray, `EN` (delay
`aH z`), `NW` at row `topIn`, `WN` at column `xvIn`, `NW` (delay `a2 z = 3 + 3z`) at row `raIn`,
`WS` at column `csIn`, `SE` onto row `ρ`, east. `Polyline.laneSpec` gives the route and its latency
`retLatency + 2 xo + 2 Lg`. The two non-affine offsets are a table (`tab`), one disjunction for
`omega`.
-/

set_option linter.unusedVariables false

namespace Answer

open LGate LGate.Piece Loop Route

/-- The parameters: the controller's output column `xo` and the fan length `Lg`. -/
structure Geo where
  xo : ℕ
  Lg : ℕ
  hxo : Kit.pitch ∣ xo
  hLg : Kit.pitch ∣ Lg

namespace Geo

/-- The zone index as an integer. -/
def zz (z : Fin 3) : ℤ := ((z : ℕ) : ℤ)
/-- Delay of the head's `EN`. -/
def aH (z : Fin 3) : ℕ := if (z : ℕ) = 0 then 5 else if (z : ℕ) = 1 then 2 else 14
/-- Delay of the second `NW`. -/
def a2 (z : Fin 3) : ℕ := 3 + 3 * (z : ℕ)
/-- Input row of the second `NW`. -/
def raIn (z : Fin 3) : ℤ := if (z : ℕ) = 0 then -59070 else if (z : ℕ) = 1 then -37434 else -15828
/-- **The tables**, as one fact for `omega`. -/
lemma tab (z : Fin 3) :
    ((z : ℕ) = 0 ∧ aH z = 5 ∧ raIn z = -59070) ∨ ((z : ℕ) = 1 ∧ aH z = 2 ∧ raIn z = -37434) ∨
    ((z : ℕ) = 2 ∧ aH z = 14 ∧ raIn z = -15828) := by
  have := z.isLt; unfold aH raIn
  rcases (by omega : (z : ℕ) = 0 ∨ (z : ℕ) = 1 ∨ (z : ℕ) = 2) with h | h | h <;> simp [h]

/-- The zone's out port. -/
def orow (z : Fin 3) : ℤ := Frame.zoneRow + Frame.zoneOutRow + Frame.zonePitch * zz z
def ocol (G : Geo) : ℤ := G.xo + G.Lg + Frame.zoneReach + Frame.zoneOutCol
/-- Input row of the first `NW`. -/
def topIn (z : Fin 3) : ℤ := -7214 + 44886 * zz z
/-- Input column of `WN`. -/
def xvIn (G : Geo) (z : Fin 3) : ℤ := G.xo + 5191 - 594 * zz z
/-- Input column of `WS`. -/
def csIn (z : Fin 3) : ℤ := -2119 + 600 * zz z
/-- The controller's row for this answer. -/
def ρ (z : Fin 3) : ℤ := 816 - 408 * zz z

variable (G : Geo) (z : Fin 3)

/-- The first climb's column. -/
def c₁ (G : Geo) (z : Fin 3) : ℤ := G.ocol + 161 - 2 * (aH z : ℤ)
/-- The second west run's row. -/
def r₂ (z : Fin 3) : ℤ := raIn z + 2 * (a2 z : ℤ) - 71

/-- **The corners**: `EN` up from the zone, `NW` over its top, `WN` up at `xvIn`, `NW` west at
    `r₂`, `WS` down at `csIn`, `SE` east into the controller's row. -/
def legs (G : Geo) (z : Fin 3) : List Polyline.Leg :=
  [⟨.EN, (orow z, G.c₁ z)⟩, ⟨.NW, (topIn z - 71, G.c₁ z)⟩, ⟨.WN, (topIn z - 71, G.xvIn z - 74)⟩,
   ⟨.NW, (r₂ z, G.xvIn z - 74)⟩, ⟨.WS, (r₂ z, csIn z - 71)⟩, ⟨.SE, (ρ z, csIn z - 71)⟩]

/-- The start: the zone's out port, lag 0. -/
def p₀ (G : Geo) (z : Fin 3) : Port := ⟨.east, (orow z, G.ocol), 0⟩
/-- 15 periods before the controller's input. -/
def F (z : Fin 3) : Port := ⟨.east, (ρ z, -30), 0⟩

/-- **The answer's bodies**: its six turn tiles. -/
def tiles (G : Geo) (z : Fin 3) : List BoundingBox := Polyline.tiles (Polyline.ray (F z)) (G.legs z)

attribute [layout] legs p₀ F tiles c₁ r₂ orow ocol topIn xvIn csIn ρ zz a2

end Geo

attribute [layout] Geo.tiles Geo.c₁ Geo.r₂ Geo.orow Geo.ocol Geo.topIn
  Geo.xvIn Geo.csIn Geo.ρ Geo.zz Geo.a2

namespace Geo

variable (G : Geo) (z : Fin 3)

/-- The coarse envelope of answer `z`: head, climb, west run over the zone, climb, west run,
    descent, east run into the controller. -/
def coarse : List BoundingBox :=
  let o := orow z; let c := G.ocol; let top := topIn z; let xv := G.xvIn z
  let ra := raIn z + 2 * (a2 z : ℤ); let cs := csIn z; let r := ρ z
  [⟨o - 150, o + 80, c - 3, c + 240⟩, ⟨top - 141, o - 40, c + 50, c + 240⟩,
   ⟨top - 141, top + 150, xv - 141, c + 240⟩, ⟨ra - 141, top + 150, xv - 141, xv + 8⟩,
   ⟨ra - 150, ra + 150, cs - 150, xv + 8⟩, ⟨ra - 150, r + 141, cs - 150, cs + 32⟩,
   ⟨r - 75, r + 141, cs - 150, 9⟩]

lemma tiles_coarse : Covered (G.tiles z) (G.coarse z) := by layout_close [coarse]

/-- **Answer `z` at lag 0**, by the polyline theorem: its ends, its latency, its corner tiles
    and its envelope. -/
theorem spec : LaneSpec (G.p₀ z) ⟨.east, (ρ z, 0), 0⟩ (Frame.retLatency + 2 * G.xo + 2 * G.Lg)
    (G.tiles z) (G.coarse z) :=
  Polyline.laneSpec (Polyline.ray (F z)) _ (G.legs z) (by layout_close [coarse])

/-- **Answer `z`**: from the zone's out port to the controller's lane `2 − z`, both at lag 2. -/
theorem laneSpec : LaneSpec ⟨.east, (orow z, G.ocol), 2⟩ ⟨.east, (ρ z, 0), 2⟩
    (Frame.retLatency + 2 * G.xo + 2 * G.Lg) (G.tiles z) (G.coarse z) :=
  (G.spec z).delay 2 (G.tiles_coarse z) (by layout_close [coarse])

noncomputable def lane : Piece := (G.laneSpec z).piece

lemma lane_tiles : Covered (G.lane z).T (G.tiles z) := (G.laneSpec z).T

/-- **Answers nest**: zone 0's route lies outside zone 1's, which lies outside zone 2's. -/
lemma coarse_sep (a b : Fin 3) (h : a < b) : BoxesSep (G.coarse a) (G.coarse b) := by
  layout_close [coarse]

end Geo

end Answer
