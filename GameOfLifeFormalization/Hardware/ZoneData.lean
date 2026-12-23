import GameOfLifeFormalization.Hardware.Comb
import GameOfLifeFormalization.Hardware.KitTiles
import GameOfLifeFormalization.Hardware.LaneData
import GameOfLifeFormalization.Hardware.ZoneCore

noncomputable section

/-!
# The zone module: its lanes

Every lane is computed from the core and the comb, none is written out. A lane's *head* goes from
its row to its output `Q`, two generations before the core input it feeds (`early2`): straight up to
a north output, or a run of `runE` (`runW`) columns before an east (west) one, the shortest that
clear the corner (`head`). Its entry, head latency and skew follow from the corners (`mk`).

* Gated lane `i` feeds factory `i`'s gated ship from row `-P/2 - P i` (`gRowOf`, `P = kitG.P`,
  the bus's lane pitch); the probe lane comes from row `P/2` (`probeRow`). They all take the feed's
  latency.
* The comb is 26 forks `fork k`, 420 rows apart, ending in a sink at fork 0's trunk. Clock lane
  `k` starts where fork `k`'s branch arrives (`cIn`), takes the comb's latency `combLat k`, and
  feeds the clock target of rank `k` by its head's column (`rank`, `src`), so the lanes never
  cross.
* The token lane runs over the top into fork 25; its latency is the least that fits (`fit`).

What a lane needs (`Feed.Lane.Ok`) is checked by `decide`.
-/

namespace ZoneData

open Feed Route LGate Polyline

/-- The cut: the column where every lane enters a zone, west of its core. -/
@[consts] def cut : ℤ := -136000

/-- The core's run: `coreM` periods from the factories to the probe's answer. -/
@[consts] def coreM : ℕ := 11160

/-- The core's first factory column and the factories' spacing. -/
@[consts] def coreσ : ℤ := -900
@[consts] def coreD : ℕ := 846

/-- The core's geometry. -/
def G₀ : ZoneCore.Geo where
  σ₀ := coreσ
  D := coreD
  M := coreM
  hσ := by norm_num [coreσ]
  hD := by norm_num [coreD]
  hC := by norm_num [coreM, coreσ, coreD]
  hM := by norm_num [coreM]

/-- The strip's far edge (`ZoneCore.Geo.σL`), in the core's constants. -/
@[consts] lemma G₀_σ₀ : G₀.σ₀ = coreσ := rfl
@[consts] lemma G₀_σL : G₀.σL = coreσ - 12 * coreD - 2 := rfl

/-- The port two generations earlier (lag below 4). -/
def early2 (p : Port) : Port :=
  if 2 ≤ p.lag then ⟨p.dir, p.phase, p.lag - 2⟩ else ⟨p.dir, p.phase - p.dir.delta, p.lag + 2⟩

/-- The shortest runs before an east and a west output whose corner clears the lane. -/
def runE : ℤ := 153
def runW : ℤ := 148

/-- The column the head to `Q` turns on. -/
def turnCol (Q : Port) : ℤ :=
  match Q.dir with
  | .east => Q.phase.2 - runE
  | .west => Q.phase.2 + runW
  | _ => Q.phase.2

/-- The head from row `ρ` to `Q`. -/
def head (ρ : ℤ) (Q : Port) : List TSpec :=
  match Q.dir with
  | .east => [⟨.EN, ρ, turnCol Q⟩, ⟨.NE, turnCol Q, Q.phase.1⟩]
  | .west => [⟨.EN, ρ, turnCol Q⟩, ⟨.NW, turnCol Q, Q.phase.1⟩]
  | _ => [⟨.EN, ρ, Q.phase.2⟩]

/-- The lane through the corners `ts` to `Q`, from the cut `cs`, of latency `C`, started two
    generations late: its entry, head latency and skew are computed. -/
def mk (ts : List TSpec) (Q : Port) (cs : ℤ) (C : ℕ) : Lane :=
  let E := ray (back Q)
  let p := (sufIn E (legsOf ts)).phase
  let Λ := (sufLat E (legsOf ts) - 4 * fd E (legsOf ts)).toNat
  ⟨ts, Q, p.1, p.2, Λ, cs, C, (C - 2 * (p.2 - cs) - Λ).toNat, 2⟩

/-- The least latency `≥ b + minSkew` that is a whole kit period and leaves a skew divisible by 8
    (for `4 ∣ b`). -/
def fit (b : ℕ) : ℕ := 15 * (b % 8) + 120 * ((b + LaneUnit.minSkew - 15 * (b % 8) + 119) / 120)

/-! ## The comb -/

/-- The fork turned for the comb: input south, trunk south, branch west. -/
def forkR : LGate 1 2 := forkLGate.reflect.rotate.rotate.rotate

def forkSpec : forkR.DelaySpec 2 where
  Mk := 1
  in_pair := by decide
  out_pair := by decide

/-- The comb's fork, two generations later (lags 0, 0, 2: phase 2, like every ship of the zone). -/
def forkC : LGate 1 2 := forkR.delay 2 forkSpec

/-- Where the comb stands: fork `k` (from the bottom) is the basic fork translated by
    `(forkA - 420 k, forkB)`. -/
def forkA : ℤ := -3076
@[consts] def forkB : ℤ := 20424

/-- Fork `k` of the comb, from the bottom. -/
def fork (k : ℕ) : LGate 1 2 := forkC.translate (forkA - 420 * k, forkB)

def sinkR : LGate 1 0 := sinkGate.rotate.rotate.rotate

/-- The sink sits where fork 0's trunk arrives, and is kept `sinkExt` periods longer: the comb's
    base latency, which every clock lane's skew is measured from. -/
def sinkT : ℤ × ℤ := (((fork 0).out 0).advance 90).phase - (sinkR.inp 0).phase
def sinkExt : ℕ := 1070

/-- The sink at the bottom of the trunk. -/
def sink : LGate 1 0 := (sinkR.translate sinkT).extend0 sinkExt

/-! ## The lanes -/


/-- Clock target `c`'s port, in the half-turned frame, two generations earlier. -/
def cQ (c : Fin 40) : Port := early2 (G₀.inp c).rotate.rotate

/-- The column the head of clock target `c` turns on. -/
def key (c : ℕ) : ℤ := turnCol (cQ ⟨c % 40, by omega⟩)

/-- The comb position of clock target `c` (`13 ≤ c < 39`): heads further west come first. -/
def rank (c : ℕ) : ℕ := ((List.range 26).filter fun d => key (13 + d) < key c).length

/-- The clock target at comb position `k`. -/
def src (k : ℕ) : Fin 40 :=
  ⟨(13 + ((List.range 26).find? fun d => rank (13 + d) = k).getD 0) % 40, by omega⟩

/-- Where clock lane `k` starts: fork `k`'s branch, half turned, two generations earlier. -/
def cIn (k : ℕ) : Port := early2 (((fork k).out 1).advance 90).rotate.rotate

/-- Clock lane `k`, in the half-turned frame. -/
def cRow (k : Fin 26) : Lane :=
  mk (head (cIn k).phase.1 (cQ (src k))) (cQ (src k)) (cIn k).phase.2 (combLat fork sink 90 k)

/-- The row of gated lane `i`: lanes a pitch apart, half a pitch above row 0 (the probe's lane is
    half a pitch below, `probeRow`). -/
@[consts] def gRowOf (i : ℕ) : ℤ := -(kitG.P : ℤ) / 2 - kitG.P * (i : ℤ)
@[consts] def probeRow : ℤ := (kitG.P : ℤ) / 2

/-- The token lane's row: the slot after the gated lanes. -/
@[consts] def tokRow : ℤ := gRowOf 13

/-- The token lane's output, before fork 25. -/
def tokQ : Port := early2 (back ((fork 25).inp 0))

/-- The token lane's column north and its row over the top. -/
@[consts] def tokWest : ℤ := -11900
@[consts] def tokTop : ℤ := -14100

/-- The token lane's corners: east on the row after the gated lanes, north, then east over the
    top. -/
def tokTs : List TSpec :=
  [⟨.EN, tokRow, tokWest⟩, ⟨.NE, tokWest, tokTop⟩, ⟨.ES, tokTop, tokQ.phase.2⟩]

/-- The token lane, from three columns west of the cut, of the least latency that fits. -/
def tRow : Lane :=
  let l := mk tokTs tokQ (cut - 3) 0
  mk tokTs tokQ (cut - 3) (fit (2 * (l.x - l.cs) + l.Λ).toNat)

/-- **The feed's latency**: the token lane, its wire into the comb, and the comb. -/
def feedLatency : ℕ := tRow.C + 4 * Kit.ships + combLat fork sink 90 26

/-- The gated lanes, in the core's order: factory `i`'s gated ship, then the probe. They take
    the feed's latency. -/
def gRow (i : Fin 14) : Lane :=
  let Q := early2 (G₀.inp (if (i : ℕ) < 13 then ⟨i, by omega⟩ else 39))
  mk (head (if (i : ℕ) < 13 then gRowOf i else probeRow) Q) Q cut feedLatency

/-- The feed's latency, evaluated. -/
@[consts] theorem feedLatency_eq : feedLatency = 430380 := by decide +kernel

/-- The gated lanes. -/
def gated (i : Fin 14) : LaneData := ⟨gRow i, by fin_cases i <;> decide +kernel⟩

/-- The clock lanes in comb order. -/
def clocks : List LaneData := List.ofFn fun i => ⟨cRow i, by fin_cases i <;> decide +kernel⟩

def tok : LaneData := ⟨tRow, by decide +kernel⟩

/-- Core input `c` is output `permTab c` of the local gate: gated lanes first, the probe's lane
    13, then the clock lanes in comb order. -/
def permTab (c : Fin 40) : Fin 40 :=
  if (c : ℕ) < 13 then c else if (c : ℕ) = 39 then 13 else ⟨(14 + rank c) % 40, by omega⟩

end ZoneData
