import GameOfLifeFormalization.Hardware.Bus
import GameOfLifeFormalization.Hardware.Polyline

/-!
# The looped lanes

The `w` looped lanes of the controller. Lane `i` (`j = w − 1 − i`) leaves `F` east at row `ρ = r₀ +
P i` (the bus's lane pitch), column `xo`, turns `ES` at column `e = xo + E₀ + step j`, `SW` at row
`Rr = ρ + R₀ + 2 step j`, `WN` at column `Wc = −(Xs + wMargin + step j)`, `NE` at row `ρ`
(`step = 420`, `wMargin = 111`), then runs through a skewer of skew `S =
σ₀ + nest i` and length `Xs` and a ray back into `F` at column 0. The lanes nest (lane 0 outermost)
and the skewers equalise the latency. Built at lag 0, delayed by 2 (`F` runs at lag 2); all
separations are linear, between lanes from five coarse boxes each (`coarse`).
-/

namespace Loop

open LGate LGate.Piece

/-- Nested lanes turn `step` columns apart, and their bottoms are `2 step` rows apart. -/
@[consts] def step : ℕ := 420
/-- The margin of the west turn's column past the skewer. -/
@[consts] def wMargin : ℕ := 111

/-- The extra skew of each lane inside another (lane `i` has skew `σ₀ + nest i`): what the next
    lane out runs further, two generations a cell: `step` east, `2 step` down, `2 step` west,
    `2 step` up and `step` back east. -/
@[consts] def nest : ℕ := 2 * (step + 2 * step + 2 * step + 2 * step + step)

/-- A right turn's run, in cells, from its input to its vertex and from its vertex to its output
    (`runIn_spec`, `runOut_spec`: `Turn.ES`; the other right turns are it rotated). -/
@[consts] def runIn : ℕ := 74
@[consts] def runOut : ℕ := 91

lemma runIn_spec : (runIn : ℤ) = (Polyline.off .ES).2 - (turnIn .ES).phase.2 := by decide
lemma runOut_spec : (runOut : ℤ) = (turnOut .ES).phase.1 - (Polyline.off .ES).1 := by decide

/-- The cells of a lane besides those of `xo`, `E₀`, `R₀`, `Xs` and the nesting: a vertex is a turn
    input's `runIn` past the column or row it turns at, which adds `runIn` to the east run, the
    descent, the ascent and the run back, `2 runIn` to the west run, and `wMargin` to the west and
    the back runs. -/
@[consts] def fixedCells : ℕ := 6 * runIn + 2 * wMargin

/-- What a corner takes beyond two generations a cell: a turn's `turnLatency`, less its
    `runIn + runOut` cells, less the two generations its output is into its period. -/
@[consts] def cornerExtra : ℕ := turnLatency - 2 * (runIn + runOut) - 2

/-- The parameters of the looped lanes. -/
structure Geo where
  xo : ℕ
  r₀ : ℤ
  w : ℕ
  E₀ : ℕ
  R₀ : ℕ
  Xs : ℕ
  σ₀ : ℕ
  hxo : Kit.pitch ∣ xo
  hE₀ : Kit.pitch ∣ E₀
  hE₀' : 60 ≤ E₀
  hR₀ : R₀ % Kit.pitch = 29
  hR₀' : 149 ≤ R₀
  hXs : Kit.pitch ∣ Xs
  hσ : 120 ∣ σ₀
  hσ' : LaneUnit.minSkew ≤ σ₀
  room : 2 * (σ₀ + nest * (w - 1)) + 180 ≤ 3 * Xs

namespace Geo

variable (G : Geo) (i : Fin G.w)

/-- The nesting index: 0 for the innermost lane. -/
def j : ℕ := G.w - 1 - i
def ρ : ℤ := G.r₀ + (kitG.P : ℤ) * (i : ℕ)
def e : ℤ := G.xo + G.E₀ + step * (G.j i : ℤ)
def Rr : ℤ := G.ρ i + G.R₀ + 2 * step * (G.j i : ℤ)
def Wc : ℤ := -(G.Xs + wMargin + step * (G.j i : ℤ))
def S : ℕ := G.σ₀ + nest * (i : ℕ)

lemma skew_ok : 8 ∣ G.S i ∧ LaneUnit.minSkew ≤ G.S i ∧ Kit.period ∣ 2 * G.Xs + G.S i ∧ 2 * G.S i + 180 ≤ 3 * G.Xs := by
  have := G.hσ; have := G.hσ'; have := G.room; have := G.hXs; have hi := i.isLt
  unfold S
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := G.hσ; exact ⟨Kit.ships * t + 840 * i, by (simp only [consts] at *; omega)⟩
  · (simp only [consts] at *; omega)
  · obtain ⟨t, ht⟩ := G.hσ; obtain ⟨u, hu⟩ := G.hXs; exact ⟨u + 2 * t + 112 * i, by (simp only [consts] at *; omega)⟩
  · have : nest * (i : ℕ) ≤ nest * (G.w - 1) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- The skewer of lane `i`. -/
noncomputable def unit : LaneUnit kitG :=
  Classical.choose (skewerX (G.S i) G.Xs (G.skew_ok i).1 (G.skew_ok i).2.1 (G.skew_ok i).2.2.1
    (G.skew_ok i).2.2.2)

lemma unit_spec : (G.unit i).skew = G.S i ∧ (G.unit i).X = G.Xs :=
  Classical.choose_spec (skewerX (G.S i) G.Xs (G.skew_ok i).1 (G.skew_ok i).2.1
    (G.skew_ok i).2.2.1 (G.skew_ok i).2.2.2)

lemma unit_inp : (G.unit i).g.inp 0 = ⟨.east, (0, 0), 0⟩ := by
  rw [(G.unit i).hinp 0]; simp [BusGeom.lane]

lemma unit_out : (G.unit i).g.out 0 = ⟨.east, (0, G.Xs), 0⟩ := by
  rw [(G.unit i).hout 0, (G.unit_spec i).2]; simp [BusGeom.lane]

/-- The corners of lane `i`: `ES` at column `e + runIn`, `SW` at row `Rr + runIn`, `WN` at column
    `Wc − runIn`, `NE` back on row `ρ`. -/
def legs : List Polyline.Leg :=
  [⟨.ES, (G.ρ i, G.e i + runIn)⟩, ⟨.SW, (G.Rr i + runIn, G.e i + runIn)⟩,
   ⟨.WN, (G.Rr i + runIn, G.Wc i - runIn)⟩, ⟨.NE, (G.ρ i, G.Wc i - runIn)⟩]

/-- The start of lane `i`: `F`'s output on row `ρ`. -/
def p₀ : Port := ⟨.east, (G.ρ i, G.xo), 0⟩

noncomputable def p₅ : Piece := (ofUnit (G.unit i)).translate (G.ρ i, -60 - G.Xs)
def p₆ : Piece := Piece.ray ⟨.east, (G.ρ i, -30), 0⟩ 15 le_rfl (dvd_refl Kit.ships)

end Geo

attribute [layout] bs_nil_l bs_nil_r bs_cons_l bs_append_l Piece.cat_T Piece.cat_P Piece.cat_out
  Piece.translate_T Piece.translate_P Piece.translate_g Piece.ray_T Piece.ray_P Piece.ray_out
  Piece.ray_inp Piece.cor

namespace Geo

variable (G : Geo) (i : Fin G.w)

lemma unitPiece_T (U : LaneUnit kitG) : (ofUnit U).T = [unitT U.X] := rfl
lemma unitPiece_P (U : LaneUnit kitG) : (ofUnit U).P = [unitP U.X] := rfl
lemma unitPiece_g (U : LaneUnit kitG) : (ofUnit U).g = U.g := rfl

attribute [layout] legs p₀ p₅ p₆ Piece.cat_inp unitPiece_T unitPiece_P unitPiece_g
  LGate.translate_inp unit_inp unit_out unit_spec unitT unitP Port.mk.injEq Prod.mk.injEq ρ e Rr Wc
  j

/-- **The tail of lane `i`**: its skewer and, 15 periods on, the ray into `F`. -/
noncomputable def tail : Piece := (G.p₅ i).cat 15 (G.p₆ i) (by layout_close [Piece.Cond])

attribute [layout] tail

/-- The latency of every lane: two generations a cell, four corners, the skewer's skew. -/
def L : ℕ := 2 * fixedCells + 4 * cornerExtra + 4 * G.E₀ + 4 * G.R₀ + 2 * G.xo + 4 * G.Xs + G.σ₀ +
  nest * (G.w - 1)

lemma latency_eq : 60 + 2 * Polyline.base₀ (G.tail i) (G.p₀ i) (G.legs i) +
    Polyline.sufLat (G.tail i) (G.legs i) = (G.L : ℤ) := by
  have hu : (G.unit i).g.latency = 2 * G.Xs + G.S i := by
    have h := (G.unit_spec i).1; simp only [LaneUnit.skew, (G.unit_spec i).2] at h; omega
  have h2 : nest * (G.w - 1) = nest * (i : ℕ) + nest * (G.w - 1 - i) := by layout_close
  layout_close [Piece.cat_latency, LGate.translate_latency, unitPiece_g, hu, Piece.ray_latency, L, S,
    unit_inp]

/-- The bodies of lane `i`: its four corner tiles and its skewer. -/
noncomputable def tilesL : List BoundingBox := Polyline.tiles (G.tail i) (G.legs i)

attribute [layout] tilesL

/-- Five boxes holding lane `i`: the east run with its turn, the east descent, the bottom with both
    its turns, the west ascent, the west run with its turn and skewer. -/
def coarse : List BoundingBox :=
  [⟨G.ρ i - 76, G.ρ i + 130, G.xo, G.e i + 111⟩, ⟨G.ρ i + 91, G.Rr i + 39, G.e i + 70, G.e i + 75⟩,
   ⟨G.Rr i - 56, G.Rr i + 150, G.Wc i - 111, G.e i + 150⟩,
   ⟨G.ρ i + 35, G.Rr i - 17, G.Wc i - 75, G.Wc i - 70⟩,
   ⟨G.ρ i - kitG.A₁, G.ρ i + kitG.A₂, G.Wc i - 150, 9⟩]

lemma tiles_coarse : Covered (G.tilesL i) (G.coarse i) := by layout_close [coarse]

/-- **Lane `i` at lag 0**, by the polyline theorem: its ends, its latency, its corner tiles and
    skewer, and its envelope. -/
theorem spec : LaneSpec (G.p₀ i) ⟨.east, (G.ρ i, 0), 0⟩ G.L (G.tilesL i) (G.coarse i) :=
  Polyline.laneSpec (G.tail i) _ (G.legs i) (by layout_close [coarse])
    (hL := G.latency_eq i)

/-- **Lane `i`**, at the lag of `F`. -/
theorem laneSpec : LaneSpec ⟨.east, (G.ρ i, G.xo), 2⟩ ⟨.east, (G.ρ i, 0), 2⟩ G.L (G.tilesL i)
    (G.coarse i) :=
  (G.spec i).delay 2 (G.tiles_coarse i) (by layout_close [coarse])

noncomputable def lane : Piece := (G.laneSpec i).piece

lemma lane_T_tiles : Covered (G.lane i).T (G.tilesL i) := (G.laneSpec i).T

/-- **Lanes nest**: lane `b > a` lies inside lane `a`'s U. -/
lemma coarse_sep (a b : Fin G.w) (h : a < b) : BoxesSep (G.coarse a) (G.coarse b) := by
  layout_close [coarse, ρ, e, Rr, Wc, j]

/-- **The looped lanes**: `w` lanes side by side, each from `(ρ i, xo)` back to
    `(ρ i, 0)` at lag 2, all of latency `L`. -/
noncomputable def bus : {g : LGate G.w G.w // IsBus (fun i => (G.lane i).g) (fun i => (G.lane i).T)
    G.coarse G.L g} :=
  lanes G.w (fun i => (G.lane i).g) (fun i => (G.lane i).T) G.coarse G.L
    (fun i => (G.laneSpec i).latency) (fun i => (G.lane i).hfn) (fun i => (G.lane i).hper)
    (fun i => ⟨(G.lane i).hT.trans ((G.lane_T_tiles i).trans (G.tiles_coarse i)),
      (G.lane i).hP.trans (G.laneSpec i).P⟩)
    (fun i => (G.lane i).hT) (fun a b h => G.coarse_sep a b h)

end Geo

end Loop
