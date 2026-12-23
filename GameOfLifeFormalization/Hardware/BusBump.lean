import GameOfLifeFormalization.Hardware.Bend
import GameOfLifeFormalization.Hardware.StdBlock

/-!
# Lane units and the delay unit of a bus

A *lane unit* is a one-lane east gate in a bus band, like a width-1 `StdBlock` of any length `X` and
latency `0 mod 60`; its *skew* is `latency - 2X`. `LaneUnit.seq` (30 columns apart, skews add),
`LaneUnit.ray n` (skew 0) and `jogU a` (height `222 - 2a`, skew `1272 - 8a`) on the kit bus
`kitG`. Only the jog is concrete, and its boxes are linear in `a` (`omega`). The bump of the kit
(`jogBump`) is `jogU bumpA`, the one unit a whole number of pitches long (`bumpA_unique`):
`X = 480`, latency `2160 = 2·480 + σ`, so the skew unit `σ = 1200` is its skew.
-/

set_option linter.unusedSimpArgs false

/-- A straight east lane on row 0 from column `c`, 15 periods long. -/
def laneRay (c : ℤ) : LGate 1 1 := LGate.rayL ⟨.east, (0, c), 0⟩ 15 (by norm_num)

lemma laneRay_out (c : ℤ) : (laneRay c).out 0 = ⟨.east, (0, c + 30), 0⟩ := by
  simp [laneRay, LGate.rayL, Port.advance, Direction.delta]

/-- The bump's delay: the one `a ∈ [3, 14]` whose delay unit `jogU a` (`444 + 4a` long,
    `jogU_X`) is a whole number of pitches long (`bumpA_unique`). -/
@[consts] def bumpA : ℕ := 9

/-- The concrete bus of the kit: lanes 544 rows apart, the band 300 above and 100 below a lane,
    and the skew unit the bump's skew `1272 - 8 bumpA` (`jogU_skew`). -/
def kitG : BusGeom where
  P   := 544
  A₁  := 300
  A₂  := 100
  hA₁ := by norm_num
  hA₂ := by norm_num
  hP  := by norm_num
  σ   := 1272 - 8 * bumpA
  hσ  := by decide

lemma kitG_P : kitG.P = 544 := rfl
lemma kitG_A₁ : kitG.A₁ = 300 := rfl
lemma kitG_A₂ : kitG.A₂ = 100 := rfl
-- The bus's numbers where layouts use them, as integers.
@[simp, layout, consts] lemma kitG_P_int : (kitG.P : ℤ) = 544 := rfl
@[simp, layout, consts] lemma kitG_A₁_int : (kitG.A₁ : ℤ) = 300 := rfl
@[simp, layout, consts] lemma kitG_A₂_int : (kitG.A₂ : ℤ) = 100 := rfl

/-- The down bend by one lane: `downBend dropM dropB` drops by `162 + 30 dropM + 2 dropB = P`
    (`downBend_out`). -/
def dropM : ℕ := (kitG.P - 162) / Kit.pitch
def dropB : ℕ := (kitG.P - 162) % Kit.pitch / 2

lemma drop_eq : 162 + Kit.pitch * dropM + 2 * dropB = kitG.P := by decide

/-- The bend down by one lane. -/
def dropBend : LGate 1 1 := downBend dropM dropB (by decide) (by decide)

lemma dropBend_inp : dropBend.inp 0 = ⟨.east, (-75, 1 + 2 * (dropB : ℤ)), 0⟩ := downBend_inp ..
lemma dropBend_out :
    dropBend.out 0 = ⟨.east, (87 + 2 * (dropB : ℤ) + 30 * dropM, 163), 0⟩ := downBend_out ..

attribute [layout] BusGeom.ProcOK BusGeom.RowsOK BusGeom.TightOK BusGeom.Band Nat.cast_one sub_self zero_mul
  zero_add

/-- A one-lane identity `Block` in the band of `G`, of any length. -/
structure LaneUnit (G : BusGeom) extends Block G 1 where
  hfn : g.fn = id

namespace LaneUnit

variable {G : BusGeom}

/-- What the unit costs over a straight lane. -/
def skew (A : LaneUnit G) : ℤ := A.g.latency - 2 * (A.X : ℤ)

/-- `A` then `B`, 30 columns apart (`Block.seq`). -/
def seq (A B : LaneUnit G) : LaneUnit G where
  __ := A.toBlock.seq B.toBlock
  hfn := by change BFun.seq A.g.fn B.g.fn = id; rw [A.hfn, B.hfn]; rfl

@[simp] lemma seq_X (A B : LaneUnit G) : (A.seq B).X = A.X + Kit.pitch + B.X := rfl
@[simp] lemma seq_latency (A B : LaneUnit G) :
    (A.seq B).g.latency = A.g.latency + 60 + B.g.latency := rfl

lemma seq_skew (A B : LaneUnit G) : (A.seq B).skew = A.skew + B.skew := by
  simp only [skew, seq_X, seq_latency, consts]; push_cast; ring

/-- A straight lane of `n` periods. -/
def ray (G : BusGeom) (n : ℕ) (hn : Kit.ships ∣ n) (hn₀ : Kit.ships ≤ n) : LaneUnit G where
  g := LGate.rayL (G.lane 0 0) n (by (simp only [consts] at *; omega))
  X := 2 * n
  hinp i := by rw [fin1_eq i 0]; rfl
  hout i := by
    rw [fin1_eq i 0]
    simp only [LGate.rayL, BusGeom.lane, Port.advance, Direction.delta, Matrix.cons_val_fin_one,
      Port.mk.injEq, true_and, and_true, LGate.free_inp, LGate.free_out, LGate.free_procs, LGate.free_latency, LGate.free_tight, LGate.free_fn]
    ext <;> simp; ring
  hper := one_dvd _
  hlat := by obtain ⟨q, rfl⟩ := hn; exact ⟨q, by simp only [LGate.rayL, consts, LGate.free_inp, LGate.free_out, LGate.free_procs, LGate.free_latency, LGate.free_tight, LGate.free_fn]; ring⟩
  hfn := rfl
  htight b hb := by simp [LGate.rayL] at hb
  hprocs b hb := by
    simp only [LGate.rayL, List.mem_singleton, LGate.free_inp, LGate.free_out, LGate.free_procs, LGate.free_latency, LGate.free_tight, LGate.free_fn] at hb
    subst hb
    rw [G.lane_corridor]
    have h₁ := G.hA₁; have h₂ := G.hA₂
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> omega

@[simp] lemma ray_X (n hn hn₀) : (ray G n hn hn₀).X = 2 * n := rfl
lemma ray_skew (n hn hn₀) : (ray G n hn hn₀).skew = 0 := by
  simp only [skew, ray, LGate.rayL, LGate.free_inp, LGate.free_out, LGate.free_procs, LGate.free_latency, LGate.free_tight, LGate.free_fn]; push_cast; ring

end LaneUnit

/-- The jog of height `222 - 2a`, 60 columns along the lane. -/
def jogP (a : ℕ) (ha : 3 ≤ a) (ha' : a ≤ 14) : LGate 1 1 :=
  (jog 1 a le_rfl ha ha').translate (-71, 60)

lemma jogP_inp (a ha ha') : (jogP a ha ha').inp 0 = ⟨.east, (0, 60), 0⟩ := by
  rw [jogP, LGate.translate_inp, jog_inp]; rfl

lemma jogP_out (a ha ha') : (jogP a ha ha').out 0 = ⟨.east, (0, 384 + 4 * (a : ℤ)), 0⟩ := by
  rw [jogP, LGate.translate_out, jog_out]
  simp only [Port.translate, Port.mk.injEq, true_and, and_true]
  ext <;> simp; ring

lemma jogP_latency (a ha ha') : (jogP a ha ha').latency = 1920 := by
  rw [jogP, LGate.translate_latency, jog_latency]

lemma jogP_period (a ha ha') : (jogP a ha ha').period = Kit.period := by
  rw [jogP, LGate.translate_period, jog, LGate.seq_period, upBend, LGate.seq_period,
    LGate.translate_period, neD_period, enTile_shape.2.2.2.2.2, LGate.translate_period, downBend,
    LGate.seq_period, esD_period, LGate.translate_period, seD_shape.2.2.2.2.2]
  simp only [Nat.lcm_self]

attribute [layout] jogP jog jogSpec List.append_nil

section
variable (a : ℕ) (ha : 3 ≤ a) (ha' : a ≤ 14)

def leadSpecU : LGate.SeqSpec (laneRay 0) (jogP a ha ha') where
  M := Kit.ships
  wire j := by rw [fin1_eq j 0, laneRay_out, jogP_inp]; simp [Port.advance, Direction.delta]
  div₂₁ := by rw [jogP_period]; exact ⟨1, rfl⟩
  div₂M := by rw [jogP_period]; exact ⟨1, rfl⟩
  sep_bodies := by simp [laneRay, LGate.rayL, BoxesSep]
  sep_proc₁ := by layout_close [laneRay, LGate.rayL]
  sep_proc₂ := by simp [laneRay, LGate.rayL, BoxesSep]
  sep_w₁ j := by simp [laneRay, LGate.rayL, BoxesSep]
  sep_w₂ j := by rw [fin1_eq j 0, laneRay_out]; layout_close

/-- Lead-in, then the jog. -/
def leadJogU : LGate 1 1 := (laneRay 0).seq (jogP a ha ha') (leadSpecU a ha ha')

def tailSpecU : LGate.SeqSpec (leadJogU a ha ha') (laneRay (414 + 4 * a)) where
  M := Kit.ships
  wire j := by
    rw [fin1_eq j 0, leadJogU, LGate.seq_out, jogP_out]
    simp only [laneRay, LGate.rayL, Port.advance, Direction.delta, Matrix.cons_val_fin_one,
      Port.mk.injEq, true_and, and_true, LGate.free_inp, LGate.free_out, LGate.free_procs, LGate.free_latency, LGate.free_tight, LGate.free_fn]
    ext <;> simp; ring
  div₂₁ := one_dvd _
  div₁M := by show Nat.lcm 1 (jogP a ha ha').period ∣ 4 * Kit.ships; rw [jogP_period]; decide
  div₂M := one_dvd _
  div₁₂ := by show Nat.lcm 1 (jogP a ha ha').period ∣ 4 * Kit.ships; rw [jogP_period]; decide
  sep_bodies := by simp [laneRay, LGate.rayL, BoxesSep]
  sep_proc₁ := by simp [laneRay, LGate.rayL, BoxesSep]
  sep_proc₂ := by
    show BoxesSep (([] : List BoundingBox) ++ (jogP a ha ha').tight) _
    layout_close [laneRay, LGate.rayL]
  sep_w₁ j := by
    rw [fin1_eq j 0]
    show BoxesSep (([] : List BoundingBox) ++ (jogP a ha ha').tight)
      [((jogP a ha ha').out 0).corridor Kit.ships]
    rw [jogP_out]; layout_close
  sep_w₂ j := by simp [laneRay, LGate.rayL, BoxesSep]

/-- **The delay unit.** A jog of height `222 - 2a` between two rays, as a
    lane unit of the kit bus. -/
def jogU : LaneUnit kitG where
  g := (leadJogU a ha ha').seq (laneRay (414 + 4 * a)) (tailSpecU a ha ha')
  X := 444 + 4 * a
  hinp i := by
    rw [fin1_eq i 0]; show (laneRay 0).inp 0 = _
    simp [laneRay, LGate.rayL, BusGeom.lane]
  hout i := by
    rw [fin1_eq i 0]; show (laneRay (414 + 4 * a)).out 0 = _
    rw [laneRay_out]; simp [BusGeom.lane]; ring
  hper := by
    show Nat.lcm (Nat.lcm 1 (jogP a ha ha').period) 1 ∣ Kit.period
    rw [jogP_period]; decide
  hlat := by
    show Kit.period ∣ (4 * Kit.ships + 4 * Kit.ships + (jogP a ha ha').latency) + 4 * Kit.ships + 4 * Kit.ships
    rw [jogP_latency]; exact ⟨36, by simp only [consts]⟩
  hfn := rfl
  htight := by
    layout_close [seq_tight, leadJogU, laneRay, LGate.rayL, LGate.free_tight, BusGeom.TightOK,
      BusGeom.RowsOK, kitG]
  hprocs := by
    layout_close [seq_procs, seq_tight, leadJogU, LGate.SeqSpec.corridors, leadSpecU, tailSpecU,
      laneRay, LGate.rayL, LGate.seq_out, jogP_out, LGate.free_procs, LGate.free_tight,
      BusGeom.ProcOK, BusGeom.Band, BusGeom.RowsOK, kitG, Prod.fst_add, Prod.snd_add]

lemma jogU_X : (jogU a ha ha').X = 444 + 4 * a := rfl

/-- Only the bump's delay makes the unit a whole number of pitches long. -/
lemma bumpA_unique : Kit.pitch ∣ (jogU a ha ha').X ↔ a = bumpA := by
  simp only [jogU_X, consts]
  omega

/-- The unit costs `1272 - 8a` over a straight lane. -/
lemma jogU_skew : (jogU a ha ha').skew = 1272 - 8 * a := by
  have h : (jogU a ha ha').g.latency = 2160 := by
    show (4 * Kit.ships + 4 * Kit.ships + (jogP a ha ha').latency) + 4 * Kit.ships + 4 * Kit.ships = _
    rw [jogP_latency]; rfl
  rw [LaneUnit.skew, h, jogU_X]; push_cast; ring

end

/-- **The bump**: `jogU bumpA` as a width-1 standard block of the kit bus. -/
def jogBump : StdBlock kitG 1 where
  __ := (jogU bumpA (by decide) (by decide)).toBlock
  k := 1
  hlat := by
    show (4 * Kit.ships + 4 * Kit.ships + (jogP bumpA _ _).latency) + 4 * Kit.ships
      + 4 * Kit.ships = _
    rw [jogP_latency]; rfl
  hX := ((bumpA_unique bumpA (by decide) (by decide)).2 rfl)
