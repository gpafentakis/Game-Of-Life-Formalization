import GameOfLifeFormalization.Hardware.Answer
import GameOfLifeFormalization.Hardware.Loop
import GameOfLifeFormalization.Hardware.Polyline

/-!
# The return tails of the token

Zone `z`'s token comes up at lag 0 on column `xt = xo + xtOff − colStep z` from row `T0`, where
its middle ray ends (`zoneTick / 2` rows above `B_z − Lg`), climbs to row `U`, turns `NE` then
`ES` onto `xf = xt + df`, and comes down to `P`, the start of tree `z` (`Prow`: the fork's row, less
the descent the tree's latency leaves). `U` is where the tail takes `retLatency + 2 xo + 2 Lg`: two
generations a cell and `176` for its two turns. The trees' geometry is set here (`OddTree` builds
them).
-/

set_option linter.unusedVariables false

namespace TokenReturn

open LGate LGate.Piece Loop Route

/-- The climbs' column `xo + xtOff - colStep z`; the descents are `df` further east. -/
@[consts] def xtOff : ℤ := 2010
@[consts] def colStep : ℤ := 900
@[consts] def df : ℤ := 589
/-- The middle rays' tops `B_z = (bRow + bStep z - Lg, xt)`. -/
@[consts] def bRow : ℤ := -2060
@[consts] def bStep : ℤ := 1800
/-- The trees' forks, on row `forkRow + forkStep z`; the branches come down on column
    `xo + xcOff - xcStep z`. -/
@[consts] def forkRow : ℤ := -2167
@[consts] def forkStep : ℤ := 31250
@[consts] def xcOff : ℤ := 3601
@[consts] def xcStep : ℤ := 300
/-- Where branch 0 ends (`A_0`): where the fan's token, on the zone's token row (lane slot 13),
    turns down onto `xc`, 50 rows on. -/
@[consts] def aRow : ℤ := Frame.zoneRow + ZoneData.tokRow + 50 - xcOff
/-- **The branch's latency** for zone 0, and what each further zone adds: two generations a cell
    from the fork's branch output (`116` east of `xf`, `71` below the fork's row) east to `xc`,
    then south to `A_z`, and `86` for its turn. -/
@[consts] def treeLat : ℕ := (2 * ((xcOff - xtOff - df - 116) + (aRow - forkRow - 71)) + 86).toNat
@[consts] def treeLatStep : ℕ :=
  (2 * ((colStep - xcStep) + (Frame.zonePitch + xcStep - forkStep))).toNat
/-- `Prow` at `xo = k = 0` and its step: `forkRow + forkStep z - 60 - 2 nd` with
    `nd = xo / 2 + 300 k - 150 - (treeLat + treeLatStep z) / 4`. -/
@[consts] def pRow : ℤ := forkRow - 60 + 300 + (treeLat : ℤ) / 2
@[consts] def pStep : ℤ := forkStep + (treeLatStep : ℤ) / 2
/-- `U` at `xo = Lg = k = 0` and its step. The tail climbs from `T0` to `U`, runs `df` east and
    comes down to `Prow`: two generations a cell, and `176` for its two turns, make
    `retLatency + 2 xo + 2 Lg` when
    `U = (T0 + Prow + df) / 2 - (retLatency + 2 xo + 2 Lg - 176) / 4`. -/
@[consts] def uRow : ℤ :=
  (bRow - ((Frame.zoneTick / 2 : ℕ) : ℤ) + pRow + df - ((Answer.retLatency : ℤ) - 176) / 2) / 2
@[consts] def uStep : ℤ := (bStep + pStep) / 2
/-- The smallest `Lg`: a margin, as the fan and the middle rays need only a few thousand
    columns. -/
@[consts] def lgMin : ℕ := 300000

/-- **The smallest `xo`**, a multiple of 30: tail 2's lowest box (`Prow + 10`) ends 3 rows above
    the answers' highest (`r₂ − 150`, `ReturnBus`). -/
@[consts] def xoMin : ℕ := (30 * ((pRow + 2 * pStep + 163 - Answer.Geo.r₂Row + 29) / 30)).toNat

/-- The parameters: the controller's output column `xo`, the fan length `Lg` and
    the controller's latency step `k` (its latency is `2 xo + 1200 k`). -/
structure Geo where
  xo : ℕ
  Lg : ℕ
  k : ℕ
  hxo : Kit.pitch ∣ xo
  hLg : Kit.pitch ∣ Lg
  /-- The tail's descent is at least a period long (`Prow − U ≥ 151`). -/
  hk : 300 * (k : ℤ) + 151 ≤ pRow - uRow + Lg
  hxo' : xoMin ≤ xo
  hLg' : lgMin ≤ Lg

namespace Geo

/-- The row the tail starts on. -/
def T0 (G : Geo) (z : Fin 3) : ℤ :=
  bRow + bStep * Frame.zz z - G.Lg - ((Frame.zoneTick / 2 : ℕ) : ℤ)
/-- The tail's climbing column. -/
def xt (G : Geo) (z : Fin 3) : ℤ := G.xo + xtOff - colStep * Frame.zz z
/-- The tail's descending column. -/
def xf (G : Geo) (z : Fin 3) : ℤ := G.xt z + df
/-- The row of `P`: tree `z`'s fork row, less 60 for a ray and less twice its descent `nd`, the
    periods the controller's latency `2 xo + 1200 k` leaves after the fork and its rays (`600`)
    and the branch (`OddTree.Geo.nd`). -/
def Prow (G : Geo) (z : Fin 3) : ℤ := pRow - G.xo - 600 * G.k + pStep * Frame.zz z
/-- The row of the east run: where the tail's latency is `retLatency + 2 xo + 2 Lg`. -/
def U (G : Geo) (z : Fin 3) : ℤ := uRow - G.xo - G.Lg - 300 * G.k + uStep * Frame.zz z

variable (G : Geo) (z : Fin 3)

/-- The corners: `NE` on the climbing column, `ES` on the descending column, both on the row
    `U` of the east run. -/
def legs (G : Geo) (z : Fin 3) : List Polyline.Leg :=
  [⟨.NE, (G.U z, G.xt z)⟩, ⟨.ES, (G.U z, G.xf z)⟩]

/-- The start: the climb, lag 0. -/
def p₀ (G : Geo) (z : Fin 3) : Port := ⟨.north, (G.T0 z, G.xt z), 0⟩
/-- The end of the descent, 15 periods before `P`. -/
def F (G : Geo) (z : Fin 3) : Port := ⟨.south, (G.Prow z - 30, G.xf z), 0⟩

/-- **The tail's bodies**: the two turn tiles. -/
def tiles (G : Geo) (z : Fin 3) : List BoundingBox := Polyline.tiles (Polyline.ray (G.F z)) (G.legs z)

attribute [layout] tiles p₀ F legs xt xf U T0 Prow

/-- The coarse envelope of tail `z`: the climb, the U-turn, the descent. -/
def coarse : List BoundingBox :=
  [⟨G.U z - 150, G.T0 z + 3, G.xt z - 150, G.xt z + 6⟩,
   ⟨G.U z - 150, G.U z + 150, G.xt z - 150, G.xf z + 150⟩,
   ⟨G.U z - 150, G.Prow z + 10, G.xf z - 6, G.xf z + 150⟩]

lemma tiles_coarse : Covered (G.tiles z) (G.coarse z) := by layout_close [coarse]

/-- **Tail `z`**, by the polyline theorem: its ends, its latency, its corner tiles and its
    envelope. -/
theorem laneSpec : LaneSpec (G.p₀ z) ⟨.south, (G.Prow z, G.xf z), 0⟩
    (Answer.retLatency + 2 * G.xo + 2 * G.Lg) (G.tiles z) (G.coarse z) :=
  Polyline.laneSpec (Polyline.ray (G.F z)) _ (G.legs z) (by layout_close [coarse])

noncomputable def lane : Piece := (G.laneSpec z).piece

lemma lane_tiles : Covered (G.lane z).T (G.tiles z) := (G.laneSpec z).T

/-- **Tails lie side by side.** -/
lemma coarse_sep (a b : Fin 3) (h : a < b) : BoxesSep (G.coarse a) (G.coarse b) := by
  layout_close [coarse]

end Geo

end TokenReturn
