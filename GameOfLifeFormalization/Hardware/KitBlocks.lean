import GameOfLifeFormalization.Hardware.BusBump
import GameOfLifeFormalization.Hardware.Envelope
import GameOfLifeFormalization.Hardware.KitTiles

/-!
# The bus kit

Standard blocks for the four bus primitives on the bus `kitG` (lanes `P = 544` rows apart, band
300 above and 100 below, skew unit `σ = 1200`). A block's skew is what its latency leaves over
`2X`, in units of `σ`; a ship moves down one lane in the bend `dropBend`. With the jog bump of
`BusBump.lean` they form a `BusKit`, so
`kit_life`: every Boolean function is one standard block.

Blocks are chains of leaf tiles and bends, each with its own boxes as envelopes (`EGate.of`). Each
part is placed where its predecessor's signal arrives (`EGate.next`), lanes end in rays to the
block's length (`EGate.toCol`), idle lanes are phantoms, joints check the wiring (`EGate.Wired`),
and side conditions and bands follow from envelopes (`envelope` simp set, `BusGeom.band_of`).
Tiles with a body get their ship `0 mod 60` generations in; collision and crossing have no body and
are framed by rays into a *bridge* of latency `0 mod 60`. Every turn is a fork's copy, two
generations late, so a lane turned north meets an east lane two generations into its period.
-/

open LGate LGate.EGate

variable {n m : ℕ}

/-- A standard block of the kit from an envelope gate, of length `X` and skew what its latency
    leaves over `2X`: lanes, period, latency, length and bands checked by `decide` and the
    envelopes. -/
def StdBlock.ofE {w : ℕ} (e : EGate w w) (X : ℕ) (k : ℕ := (e.g.latency - 2 * X) / kitG.σ)
    (hinp : ∀ i : Fin w, e.g.inp i = kitG.lane i 0 := by intro i; fin_cases i <;> rfl)
    (hout : ∀ i : Fin w, e.g.out i = kitG.lane i X := by intro i; fin_cases i <;> rfl)
    (hper : e.g.period ∣ Kit.period := by decide)
    (hlat : e.g.latency = 2 * X + kitG.σ * k := by decide) (hX : Kit.pitch ∣ X := by decide)
    (hT : ∀ b ∈ e.T, kitG.TightOK w X b := by simp only [envelope, ports] <;> and_intros <;> decide)
    (hP : ∀ b ∈ e.P, kitG.ProcOK w X b := by simp only [envelope, ports] <;> and_intros <;> decide) :
    StdBlock kitG w :=
  ⟨e.g, X, k, hinp, hout, hper, hlat, hX, kitG.band_of e.hT hT, kitG.band_of e.hP hP⟩

/-- A sink for a north ship that arrives two generations into its period. -/
def sinkN2 : LGate 1 0 :=
  sinkGate.rotate.delay 2
    { Mk := 1,
      in_body := fun i => by fin_cases i; decide, out_body := fun j => j.elim0 }

/-! The leaf tiles' ports, for `ports`. -/


@[ports] lemma tile_ports :
    coll2Gate.inp 0 = ⟨.east, (0, 0), 0⟩ ∧ coll2Gate.inp 1 = ⟨.north, (16, 15), 2⟩ ∧
    coll2Gate.out 0 = ⟨.east, (0, 30), 0⟩ ∧ coll2Gate.out 1 = ⟨.north, (-14, 15), 2⟩ ∧
    cross2Gate.inp 0 = ⟨.east, (0, 0), 0⟩ ∧ cross2Gate.inp 1 = ⟨.north, (40, 23), 2⟩ ∧
    cross2Gate.out 0 = ⟨.north, (-20, 23), 2⟩ ∧ cross2Gate.out 1 = ⟨.east, (0, 60), 0⟩ ∧
    forkLGate.inp 0 = ⟨.east, (71, -30), 0⟩ ∧ forkLGate.out 0 = ⟨.east, (71, 210), 0⟩ ∧
    forkLGate.out 1 = ⟨.north, (-15, 71), 2⟩ ∧ sinkGate.inp 0 = ⟨.east, (71, 58), 0⟩ ∧
    sinkN2.inp 0 = ⟨.north, (-58, 71), 2⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

attribute [ports] enTile_shape jog_inp jog_out downBend_inp downBend_out neD_inp neD_out
attribute [envelope, ports] dropBend_inp dropBend_out dropM dropB kitG_P Kit.pitch_eq

/-- The start of lane `i`. -/
@[envelope, ports] abbrev start (i : ℕ) : Port := kitG.lane i 0

/-- The jogs used, by `(m, a)`: skew `1152 + 120m - 8a`. -/
@[envelope, ports] abbrev jogE (m a : ℕ) (hm : 1 ≤ m := by norm_num) (ha : 3 ≤ a := by norm_num)
    (ha' : a ≤ 14 := by norm_num) : EGate 1 1 :=
  of (jog m a hm ha ha')

/-- An idle lane at `p` for as long as `A` takes. -/
@[envelope, ports] def LGate.EGate.idle (A : EGate n m) (p : Port) : EGate 0 1 :=
  of (LGate.phantom p A.g.latency)

/-! Lane 0 waits in a jog (skew `σ + 40`). Lane 1 turns north and meets lane 0 in the
collision `coll2Gate`. The north survivor `b ∧ ¬a` runs into a sink. Lane 0 waits once
more (skew `σ - 40`), and lane 1 carries nothing. The collision has no body: rays frame
it into a bridge whose latency, not each part's, is a multiple of the period. -/

/-- Lane 1 turned north. -/
@[envelope, ports] def turn1 : EGate 1 1 := (ray (start 1) 1560).next 15 (of enTile)

@[envelope, ports] def inhA : EGate 2 2 := ((ray (start 0) 60).next 15 (jogE 1 10)).par turn1

/-- The bridge: rays, the collision, rays. -/
@[envelope, ports] def inhW : EGate 2 2 :=
  (((ray ⟨.east, (0, 454), 0⟩ 764).par (ray ⟨.north, (428, 881), 2⟩ 764)).next 15
    (of coll2Gate)).ext2 1 12

/-- Lane 0 waits, lane 1 into a sink. -/
@[envelope, ports] def inhS : EGate 2 1 :=
  (ray ⟨.east, (0, 934), 0⟩ sinkGate.latency).par ((of sinkN2).place 0 (-52, 881))

@[envelope, ports] def inhPost : EGate 1 1 := ((jogE 1 8).place 0 (0, 1114)).toCol 15 1500

@[envelope, ports] def inhGate : EGate 2 2 :=
  ((inhA.seq inhW 15).seq inhS 15).seq (inhPost.par (inhPost.idle (kitG.lane 1 1500))) 15

/-- **The inh block**: width 2, length 1500, skew `2σ`. -/
def inhBlock : StdBlock kitG 2 := .ofE inhGate 1500

/-! Lane 0 waits in a jog (skew `σ - 40`). Lane 1 turns north and crosses lane 0 in
`cross2Gate`, framed into a bridge. Lane 1's ship turns east 212 rows above lane 0, comes
down to lane 0 and waits in a jog of `m = 2`. Lane 0's ship goes down to lane 1 in one bend
and waits in a jog. The skews even out at `3σ`. -/

@[envelope, ports] def crossA : EGate 2 2 := ((ray (start 0) 60).next 15 (jogE 1 14)).par turn1

/-- The bridge: rays, the crossing, rays. -/
@[envelope, ports] def crossW : EGate 2 2 :=
  (((ray ⟨.east, (0, 470), 0⟩ 716).par (ray ⟨.north, (428, 881), 2⟩ 716)).next 15
    (of cross2Gate)).ext2 1 0

/-- Lane 1's ship, above lane 0: north, east, down to lane 0, wait, ray. -/
@[envelope, ports] def crossUp : EGate 1 1 :=
  (((((ray ⟨.north, (-52, 881), 2⟩ 120).next 15 (of (neD 3 (by norm_num)))).ext 15 120).next 15
    (of (downBend 1 10 le_rfl (by norm_num)))).next 15 (jogE 2 14)).toCol 15 1680

/-- Lane 0's ship: down to lane 1, wait, ray. -/
@[envelope, ports] def crossDown : EGate 1 1 :=
  (((of dropBend).place 0 (0, 950)).next 15
    (jogE 1 14)).toCol 15 1680

@[envelope, ports] def crossGateK : EGate 2 2 := (crossA.seq crossW 15).seq (crossUp.par crossDown) 15

/-- **The cross block**: width 2, length 1680, skew `3σ`. -/
def crossBlock : StdBlock kitG 2 := .ofE crossGateK 1680

/-! Lane 1's ship is eaten. Lane 0's ship meets the fork. Its through output goes down to
lane 1 in one bend. Its copy goes north, turns east (back in step: a fork's copy and a turn
each move the lag by two), and comes down to lane 0. Jogs even the skews out at `3σ`. -/

@[envelope, ports] def forkA : EGate 2 2 :=
  ((of forkLGate).place 0 (start 0).phase).par ((ray (start 1) 120).next 15 (of sinkGate))

/-- The through output: down to lane 1, wait twice, ray. -/
@[envelope, ports] def forkThrough : EGate 1 1 :=
  ((((of dropBend).place 0 (0, 300)).next 15
    (jogE 1 14)).next 15
    (jogE 1 14)).toCol 15 1410

/-- The copy: north, east, down to lane 0, wait twice, ray. -/
@[envelope, ports] def forkCopy : EGate 1 1 :=
  ((((((of (neD 9 (by norm_num))).place 0 (-146, 101)).ext 15 360).next 15
    (of (downBend 1 6 le_rfl (by norm_num)))).next 15 (jogE 1 9)).next 15 (jogE 1 9)).toCol 15 1410

@[envelope, ports] def forkB : EGate 2 2 := forkThrough.par forkCopy

/-- The fork with its outputs in lane order. -/
@[envelope, ports] def forkGateK : EGate 2 2 := (forkA.seq forkB 30).swapOut

/-- **The fork block**: width 2, length 1410, skew `3σ`. -/
def forkBlock : StdBlock kitG 2 := .ofE forkGateK 1410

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
