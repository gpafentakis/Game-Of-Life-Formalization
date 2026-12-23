import GameOfLifeFormalization.Hardware.Frame
import GameOfLifeFormalization.Hardware.Polyline

/-!
# The answer routes

Zone `z` sends its answer east from `(zoneRow + zoneOutRow + zonePitch z, xo + Lg + zoneReach +
zoneOutCol)` at lag 2 (`Probe.probe`); the controller reads it on lane `2 − z`, row `ρ = P (2 −
z)`, column 0, at lag 2. The route is a polyline (`legs`): a ray, `EN`, `NW` at row `r₁` over the
zone, `WN` at column `xv`, `NW` at row `r₂`, `WS` at column `cs`, `SE` onto row `ρ`, east.
`Polyline.laneSpec` gives the route and its latency `retLatency + 2 xo + 2 Lg`, where
`retLatency` is the route's own latency at `xo = Lg = 0`; every corner is affine in `z`.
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

/-- The row of answer 0's second west run, the highest of all. -/
@[consts] def r₂Row : ℤ := -60559

/-- The zone's out port. -/
def orow (z : Fin 3) : ℤ := Frame.zoneRow + Frame.zoneOutRow + Frame.zonePitch * Frame.zz z
def ocol (G : Geo) : ℤ := G.xo + G.Lg + Frame.zoneReach + Frame.zoneOutCol
/-- The row of the west run over the zone. -/
def r₁ (z : Fin 3) : ℤ := -4851 + Frame.zonePitch * Frame.zz z
/-- The column of the climb west of the zones. -/
def xv (G : Geo) (z : Fin 3) : ℤ := G.xo + 5191 - 594 * Frame.zz z
/-- The column of the descent west of the controller. -/
def cs (z : Fin 3) : ℤ := -2120 + 600 * Frame.zz z
/-- The controller's row for this answer. -/
def ρ (z : Fin 3) : ℤ := kitG.P * (2 - Frame.zz z)
/-- The row of the second west run. It climbs half of what the rest of the route gains per zone
    (`zonePitch` down at the start, `600` twice and a lane pitch `P` back at the end), so every
    answer is equally long. -/
def r₂ (z : Fin 3) : ℤ := r₂Row + (Frame.zonePitch - 2 * 600 - kitG.P) / 2 * Frame.zz z

variable (G : Geo) (z : Fin 3)

/-- The first climb's column. -/
def c₁ (G : Geo) : ℤ := G.ocol + 157

/-- **The corners**: `EN` up from the zone, `NW` over its top, `WN` up at `xv`, `NW` west at
    `r₂`, `WS` down at `cs`, `SE` east into the controller's row. -/
def legs (G : Geo) (z : Fin 3) : List Polyline.Leg :=
  [⟨.EN, (orow z, G.c₁)⟩, ⟨.NW, (r₁ z, G.c₁)⟩, ⟨.WN, (r₁ z, G.xv z)⟩,
   ⟨.NW, (r₂ z, G.xv z)⟩, ⟨.WS, (r₂ z, cs z)⟩, ⟨.SE, (ρ z, cs z)⟩]

/-- The start: the zone's out port, lag 2. -/
def p₀ (G : Geo) (z : Fin 3) : Port := ⟨.east, (orow z, G.ocol), 2⟩
/-- 15 periods before the controller's input. -/
def F (z : Fin 3) : Port := ⟨.east, (ρ z, -30), 2⟩

/-- **The answer's bodies**: its six turn tiles. -/
def tiles (G : Geo) (z : Fin 3) : List BoundingBox := Polyline.tiles (Polyline.ray (F z)) (G.legs z)

attribute [layout] legs p₀ F tiles c₁ r₁ r₂ orow ocol xv cs ρ

/-- The parameters `xo = Lg = 0`. -/
def zero : Geo := ⟨0, 0, dvd_zero _, dvd_zero _⟩

end Geo

/-- **The fixed part of every return lane's latency**: answer 0's latency at `xo = Lg = 0`, by
    the polyline formula (each answer adds `2 xo + 2 Lg`, two generations a cell). -/
def retLatency : ℕ := (60 + 2 * Polyline.base₀ (Polyline.ray (Geo.F 0)) (Geo.zero.p₀ 0)
  (Geo.zero.legs 0) + Polyline.sufLat (Polyline.ray (Geo.F 0)) (Geo.zero.legs 0)).toNat

/-- The fixed part, evaluated: twice the answer's 294566 cells, and 608 for its end rays and
    six turns. -/
@[consts] theorem retLatency_eq : retLatency = 589740 := by decide +kernel

namespace Geo

variable (G : Geo) (z : Fin 3)

/-- The coarse envelope of answer `z`: head, climb, west run over the zone, climb, west run,
    descent, east run into the controller. -/
def coarse : List BoundingBox :=
  let o := orow z; let c := G.ocol; let r₁ := r₁ z; let xv := G.xv z
  let r₂ := r₂ z; let cs := cs z; let r := ρ z
  [⟨o - 150, o + 80, c - 3, c + 240⟩, ⟨r₁ - 141, o - 40, c + 50, c + 240⟩,
   ⟨r₁ - 141, r₁ + 150, xv - 141, c + 240⟩, ⟨r₂ - 141, r₁ + 150, xv - 141, xv + 90⟩,
   ⟨r₂ - 150, r₂ + 150, cs - 150, xv + 90⟩, ⟨r₂ - 150, r + 141, cs - 150, cs + 100⟩,
   ⟨r - 75, r + 141, cs - 150, 11⟩]

lemma tiles_coarse : Covered (G.tiles z) (G.coarse z) := by layout_close [coarse]

/-- **Answer `z`**, by the polyline theorem: from the zone's out port to the controller's lane
    `2 − z`, both at lag 2, with its latency, its corner tiles and its envelope. -/
theorem laneSpec : LaneSpec (G.p₀ z) ⟨.east, (ρ z, 0), 2⟩ (retLatency + 2 * G.xo + 2 * G.Lg)
    (G.tiles z) (G.coarse z) :=
  Polyline.laneSpec (Polyline.ray (F z)) _ (G.legs z) (by layout_close [coarse])

noncomputable def lane : Piece := (G.laneSpec z).piece

lemma lane_tiles : Covered (G.lane z).T (G.tiles z) := (G.laneSpec z).T

/-- **Answers nest**: zone 0's route lies outside zone 1's, which lies outside zone 2's. -/
lemma coarse_sep (a b : Fin 3) (h : a < b) : BoxesSep (G.coarse a) (G.coarse b) := by
  layout_close [coarse]

end Geo

end Answer
