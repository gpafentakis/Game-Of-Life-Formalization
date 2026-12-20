import GameOfLifeFormalization.Hardware.BusBump
import GameOfLifeFormalization.Hardware.Envelope
import GameOfLifeFormalization.Hardware.KitTiles

/-!
# The bus kit

Standard blocks for the four bus primitives on the bus `kitG` (lanes 408 rows apart, band 300 above
and 100 below, skew unit 840). With the jog bump of `BusBump.lean` they form a `BusKit`, so
`kit_life`: every Boolean function is one standard block.

Blocks are chains of leaf tiles and bends, each with its own boxes as envelopes (`EGate.of`). Each
part is placed where its predecessor's signal arrives (`EGate.next`), lanes end in rays to the
block's length (`EGate.toCol`), idle lanes are phantoms, joints check the wiring (`EGate.Wired`),
and side conditions and bands follow from envelopes (`envelope` simp set, `BusGeom.band_of`).
Tiles with a body get their ship `0 mod 60` generations in; collision and crossing have no body and
are framed by rays into a *bridge* of latency `0 mod 60`. A fork's copy is half a period out of
step, so the fork block sends the copy of the copy.
-/

open LGate LGate.EGate

variable {n m : ℕ}

/-- A standard block of the kit from an envelope gate: lanes, period, latency, length and bands
    checked by `decide` and the envelopes. -/
def StdBlock.ofE {w : ℕ} (e : EGate w w) (X k : ℕ)
    (hinp : ∀ i : Fin w, e.g.inp i = kitG.lane i 0 := by intro i; fin_cases i <;> rfl)
    (hout : ∀ i : Fin w, e.g.out i = kitG.lane i X := by intro i; fin_cases i <;> rfl)
    (hper : e.g.period ∣ Kit.period := by decide)
    (hlat : e.g.latency = 2 * X + kitG.σ * k := by decide) (hX : Kit.pitch ∣ X := by decide)
    (hT : ∀ b ∈ e.T, kitG.TightOK w X b := by simp only [envelope, ports] <;> and_intros <;> decide)
    (hP : ∀ b ∈ e.P, kitG.ProcOK w X b := by simp only [envelope, ports] <;> and_intros <;> decide) :
    StdBlock kitG w :=
  ⟨e.g, X, k, hinp, hout, hper, hlat, hX, kitG.band_of e.hT hT, kitG.band_of e.hP hP⟩

/-! The leaf tiles' ports, for `ports`. -/


lemma upBend_inp (m a hm ha) : (upBend m a hm ha).inp 0 = ⟨.east, (71, 0), 0⟩ := enTile_shape.1

@[ports] lemma tile_ports :
    coll2Gate.inp 0 = ⟨.east, (0, 0), 0⟩ ∧ coll2Gate.inp 1 = ⟨.north, (10, 15), 0⟩ ∧
    coll2Gate.out 0 = ⟨.east, (0, 30), 0⟩ ∧ coll2Gate.out 1 = ⟨.north, (-20, 15), 0⟩ ∧
    cross2Gate.inp 0 = ⟨.east, (0, 0), 0⟩ ∧ cross2Gate.inp 1 = ⟨.north, (48, 13), 0⟩ ∧
    cross2Gate.out 0 = ⟨.north, (-12, 13), 0⟩ ∧ cross2Gate.out 1 = ⟨.east, (0, 60), 0⟩ ∧
    forkLGate.inp 0 = ⟨.east, (71, -30), 0⟩ ∧ forkLGate.out 0 = ⟨.east, (71, 210), 0⟩ ∧
    forkLGate.out 1 = ⟨.north, (-15, 71), 2⟩ ∧ forkLGate.reflect.inp 0 = ⟨.east, (-75, -31), 2⟩ ∧
    forkLGate.reflect.out 0 = ⟨.east, (-75, 209), 2⟩ ∧
    forkLGate.reflect.out 1 = ⟨.south, (16, 75), 0⟩ ∧ sinkGate.inp 0 = ⟨.east, (71, 0), 0⟩ ∧
    sinkGate.rotate.inp 0 = ⟨.north, (0, 71), 0⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

attribute [ports] enTile_shape neTile_shape seTile_shape jog_inp jog_out downBend_inp downBend_out
  upBend_inp upBend_out neD_inp neD_out

/-- The start of lane `i`. -/
@[envelope, ports] abbrev start (i : ℕ) : Port := kitG.lane i 0

/-- The jogs used, by `(m, a)`: rise `164 + 30m - 2a`, skew `4·rise + 120`. -/
@[envelope, ports] abbrev jogE (m a : ℕ) (hm : 1 ≤ m := by norm_num) (ha : 2 ≤ a := by norm_num)
    (ha' : a ≤ 14 := by norm_num) : EGate 1 1 :=
  of (jog m a hm ha ha')

/-- An idle lane at `p` for as long as `A` takes. -/
@[envelope, ports] def LGate.EGate.idle (A : EGate n m) (p : Port) : EGate 0 1 :=
  of (LGate.phantom p A.g.latency)

/-! Lane 0 waits in a jog of rise 186 (skew `2P + 48`). Lane 1 turns north
and meets lane 0 in the collision `coll2Gate`. The north survivor `b ∧ ¬a` runs
into a sink. Lane 0 waits once more (rise 174), and lane 1 carries nothing.
The collision has no body: rays frame it into a bridge whose latency, not each
part's, is a multiple of the period. -/

/-- Lane 1 turned north. -/
@[envelope, ports] def turn1 : EGate 1 1 := (ray (start 1) 1200).next 15 (of enTile)

@[envelope, ports] def inhA : EGate 2 2 := ((ray (start 0) 60).next 15 (jogE 1 4)).par turn1

/-- The bridge: rays, the collision, rays. -/
@[envelope, ports] def inhW : EGate 2 2 :=
  (((ray ⟨.east, (0, 378), 0⟩ 556).par (ray ⟨.north, (318, 701), 0⟩ 556)).next 15
    (of coll2Gate)).ext2 1 40

/-- Lane 0 waits, lane 1 into a sink. -/
@[envelope, ports] def inhS : EGate 2 1 :=
  (ray ⟨.east, (0, 768), 0⟩ sinkGate.rotate.latency).par ((of sinkGate.rotate).place 0 (-72, 701))

@[envelope, ports] def inhPost : EGate 1 1 := ((jogE 1 10).place 0 (0, 948)).toCol 15 1320

@[envelope, ports] def inhGate : EGate 2 2 :=
  ((inhA.seq inhW 15).seq inhS 15).seq (inhPost.par (inhPost.idle (kitG.lane 1 1320))) 15

/-- **The inh block**: width 2, length 1320, skew `2σ`. -/
def inhBlock : StdBlock kitG 2 := .ofE inhGate 1320 2

/-! Lane 0 waits in a jog of rise 166 (skew `2P - 32`). Lane 1 turns north
and crosses lane 0 in `cross2Gate`, framed into a bridge. Then lane 1's ship
turns east 166 rows above lane 0 and comes down to lane 0. Lane 0's ship goes
down to lane 1 in two bends (200 and 208 rows). Jogs of rise 200 and 170 even
the skews out at `3σ`. -/

@[envelope, ports] def crossA : EGate 2 2 := ((ray (start 0) 60).next 15 (jogE 1 14)).par turn1

/-- The bridge: rays, the crossing, rays. -/
@[envelope, ports] def crossW : EGate 2 2 :=
  (((ray ⟨.east, (0, 418), 0⟩ 480).par (ray ⟨.north, (318, 701), 0⟩ 480)).next 15
    (of cross2Gate)).ext2 1 56

/-- Lane 1's ship, above lane 0: east, down 166, wait (rise 200), ray. -/
@[envelope, ports] def crossUp : EGate 1 1 :=
  ((((of (neD 5 (by norm_num))).place 0 (-102, 701)).next 105
    (of (downBend 1 0 le_rfl (by norm_num)))).next 15 (jogE 2 12)).toCol 15 1530

/-- Lane 0's ship: down 200, down 208, wait (rise 170), ray. -/
@[envelope, ports] def crossDown : EGate 1 1 :=
  ((((of (downBend 2 2 (by norm_num) (by norm_num))).place 0 (0, 838)).next 15
    (of (downBend 2 6 (by norm_num) (by norm_num)))).next 15 (jogE 1 12)).toCol 15 1530

@[envelope, ports] def crossGateK : EGate 2 2 := (crossA.seq crossW 15).seq (crossUp.par crossDown) 30

/-- **The cross block**: width 2, length 1530, skew `3σ`. -/
def crossBlock : StdBlock kitG 2 := .ofE crossGateK 1530 3

/-! Lane 1's ship is eaten. Lane 0's ship meets the fork. Its through output
goes down to lane 1 in two bends. Its copy goes up and turns east 192 rows
above lane 0 into a reflected fork. That fork's through output is eaten, and
its copy (the copy of a copy, back in step) goes down to 150 rows below
lane 0 and climbs back to lane 0. Jogs even the skews out at `3σ`. -/

/-- A sink for a ship that arrives two generations into its period. -/
def sinkD2 : LGate 1 0 :=
  sinkGate.delay 2
    { Mk := 1,
      in_body := fun i => by fin_cases i; decide, out_body := fun j => j.elim0 }

@[envelope, ports] def forkA : EGate 2 2 :=
  ((of forkLGate).place 0 (start 0).phase).par ((ray (start 1) 120).next 15 (of sinkGate))

/-- The through output: down 200, down 208, wait (rises 166 and 170), ray. -/
@[envelope, ports] def forkThrough : EGate 1 1 :=
  (((((of (downBend 2 2 (by norm_num) (by norm_num))).place 0 (0, 270)).next 15
    (of (downBend 2 6 (by norm_num) (by norm_num)))).next 180 (jogE 1 14)).next 15
    (jogE 1 12)).toCol 15 1650

/-- The copy: north, east, the reflected fork. -/
@[envelope, ports] def forkCopy1 : EGate 1 2 :=
  ((of neTile).place 0 (-116, 101)).next 195 (of forkLGate.reflect)

/-- Its through output into a sink, its copy turned east 150 rows below lane 0. -/
@[envelope, ports] def forkCopy2 : EGate 2 1 :=
  ((of sinkD2).place 0 (-192, 974)).par ((of seTile).place 0 (79, 660))

/-- The copy of the copy: back up to lane 0, wait (rise 180), ray. -/
@[envelope, ports] def forkCopy : EGate 1 1 :=
  (((forkCopy1.seq forkCopy2 90).next 15 (of (upBend 1 7 le_rfl (by norm_num)))).next 120
    (jogE 1 7)).toCol 15 1650

@[envelope, ports] def forkB : EGate 2 2 := forkThrough.par forkCopy

/-- The fork with its outputs in lane order. -/
@[envelope, ports] def forkGateK : EGate 2 2 := (forkA.seq forkB 15).swapOut

/-- **The fork block**: width 2, length 1650, skew `3σ`. -/
def forkBlock : StdBlock kitG 2 := .ofE forkGateK 1650 3

/-- The standard block of each bus primitive. -/
def kitPrim : {w : ℕ} → BPrim w → StdBlock kitG w
  | _, .wire  => StdBlock.rays kitG 1 1
  | _, .fork  => forkBlock
  | _, .inh   => inhBlock
  | _, .cross => crossBlock

/-- **The bus kit.** Standard blocks for the four primitives and the bump. -/
def busKit : BusKit kitG where
  prim := kitPrim
  prim_fn := by
    intro w p x
    cases p
    · funext j; fin_cases j; rfl
    all_goals funext j; rcases fin2_vec_cases x with rfl | rfl | rfl | rfl <;> fin_cases j <;> rfl
  bump := jogBump
  bump_k := rfl
  bump_fn := fun x => rfl

/-- **Every Boolean function is computed in Life.** For every `F` there is a standard block on the
    bus `kitG`, fed with the inputs and one constant-true lane, that after its latency holds its
    body again and, on its output lanes, the ships of `F` of the inputs. -/
theorem life_computes {n m : ℕ} (F : BFun n m) :
    ∃ a : ℕ, ∃ B : StdBlock kitG (n + 1 + a), ∃ hm : m ≤ n + 1 + a,
      ∀ x : Fin (n + 1 + a) → Bool, x ⟨n, by omega⟩ = true →
        step^[B.g.latency] (signals (fun i => kitG.lane i 0) x ∪ B.g.body)
          = B.g.body ∪ signals (fun i => kitG.lane i B.X) (B.g.fn x) ∧
        ∀ (j : ℕ) (hj : j < m),
          B.g.fn x ⟨j, by omega⟩ = F (fun i => x ⟨i, by omega⟩) ⟨j, hj⟩ :=
  kit_life busKit F
