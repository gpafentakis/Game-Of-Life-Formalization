import GameOfLifeFormalization.Hardware.Frame
import GameOfLifeFormalization.Hardware.Loop
import GameOfLifeFormalization.Hardware.Polyline

/-!
# The return tails of the token

Zone `z`'s token comes up at lag 3 on column `xt = xo + 2009 − 900 z` from row `T0 = −211878 + 1800
z − Lg`, climbs to row `U`, turns `NE` then `ES` onto `xf = xt + 589`, and comes down to `P = (−897
− xo − 420 k + 45780 z, xf)`, the start of tree `z`. Built at lag 0, delayed by 3; latency
`retLatency + 2 xo + 2 Lg` for all `z`, `k`.
-/

set_option linter.unusedVariables false

namespace TokenReturn

open LGate LGate.Piece Loop Route

/-- Rows between two odd trees' forks; the tails keep the same spacing. -/
@[consts] def rowStep : ℤ := 23790
/-- The row of tail 0's west run, apart from the parameters. -/
@[consts] def tailRow : ℤ := -242658
/-- The smallest `xo`: the answers must clear the tails' west runs. -/
@[consts] def xoMin : ℕ := 150000

/-- The parameters: the controller's output column `xo`, the fan length `Lg` and
    the controller's latency step `k` (its latency is `2 xo + 840 k`). -/
structure Geo where
  xo : ℕ
  Lg : ℕ
  k : ℕ
  hxo : Kit.pitch ∣ xo
  hLg : Kit.pitch ∣ Lg
  hk : 105 * k ≤ 120000 + Lg / 2
  hxo' : xoMin ≤ xo
  hLg' : 300000 ≤ Lg

namespace Geo

def zz (G : Geo) (z : Fin 3) : ℤ := ((z : ℕ) : ℤ)
/-- The row the tail starts on. -/
def T0 (G : Geo) (z : Fin 3) : ℤ := -211878 + 1800 * G.zz z - G.Lg
/-- The tail's climbing column. -/
def xt (G : Geo) (z : Fin 3) : ℤ := G.xo + 2009 - 900 * G.zz z
/-- The tail's descending column. -/
def xf (G : Geo) (z : Fin 3) : ℤ := G.xo + 2598 - 900 * G.zz z
/-- The input row of the `NE`. -/
def U (G : Geo) (z : Fin 3) : ℤ := tailRow - G.xo - G.Lg - 210 * G.k + rowStep * G.zz z
/-- The row of `P`. -/
def Prow (G : Geo) (z : Fin 3) : ℤ := -897 - G.xo - 420 * G.k + 45780 * G.zz z

variable (G : Geo) (z : Fin 3)

/-- The corners: `NE` on the climbing column, `ES` on the descending column, both on the row
    `U − 74` of the east run. -/
def legs (G : Geo) (z : Fin 3) : List Polyline.Leg :=
  [⟨.NE, (G.U z - 74, G.xt z)⟩, ⟨.ES, (G.U z - 74, G.xf z)⟩]

/-- The start: the climb, lag 0. -/
def p₀ (G : Geo) (z : Fin 3) : Port := ⟨.north, (G.T0 z, G.xt z), 0⟩
/-- The end of the descent, 15 periods before `P`. -/
def F (G : Geo) (z : Fin 3) : Port := ⟨.south, (G.Prow z - 30, G.xf z), 0⟩

/-- **The tail's bodies**: the two turn tiles. -/
def tiles (G : Geo) (z : Fin 3) : List BoundingBox := Polyline.tiles (Polyline.ray (G.F z)) (G.legs z)

attribute [layout] tiles p₀ F legs xt xf U T0 Prow zz

/-- The coarse envelope of tail `z`: the climb, the U-turn, the descent. -/
def coarse : List BoundingBox :=
  [⟨G.U z - 150, G.T0 z + 3, G.xt z - 150, G.xt z + 6⟩,
   ⟨G.U z - 150, G.U z + 150, G.xt z - 150, G.xf z + 150⟩,
   ⟨G.U z - 150, G.Prow z + 10, G.xf z - 6, G.xf z + 150⟩]

lemma tiles_coarse : Covered (G.tiles z) (G.coarse z) := by layout_close [coarse]

/-- **Tail `z` at lag 0**, by the polyline theorem: its ends, its latency, its corner tiles
    and its envelope. -/
theorem spec : LaneSpec (G.p₀ z) ⟨.south, (G.Prow z, G.xf z), 0⟩
    (Frame.retLatency + 2 * G.xo + 2 * G.Lg) (G.tiles z) (G.coarse z) :=
  Polyline.laneSpec (Polyline.ray (G.F z)) _ (G.legs z) (by layout_close [coarse])

/-- **Tail `z`**, at lag 3. -/
theorem laneSpec : LaneSpec ⟨.north, (G.T0 z, G.xt z), 3⟩ ⟨.south, (G.Prow z, G.xf z), 3⟩
    (Frame.retLatency + 2 * G.xo + 2 * G.Lg) (G.tiles z) (G.coarse z) :=
  (G.spec z).delay 3 (G.tiles_coarse z) (by layout_close [coarse])

noncomputable def lane : Piece := (G.laneSpec z).piece

lemma lane_tiles : Covered (G.lane z).T (G.tiles z) := (G.laneSpec z).T

/-- **Tails lie side by side.** -/
lemma coarse_sep (a b : Fin 3) (h : a < b) : BoxesSep (G.coarse a) (G.coarse b) := by
  layout_close [coarse]

end Geo

end TokenReturn
