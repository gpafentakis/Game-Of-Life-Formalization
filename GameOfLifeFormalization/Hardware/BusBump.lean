import GameOfLifeFormalization.Hardware.Bend
import GameOfLifeFormalization.Hardware.StdBlock

/-!
# Lane units and the delay unit of a bus

A *lane unit* is a one-lane east gate in a bus band, like a width-1 `StdBlock` of any length `X` and
latency `0 mod 60`; its *skew* is `latency - 2X`. `LaneUnit.seq` (30 columns apart, skews add),
`LaneUnit.ray n` (skew 0) and `jogU m a` (height `164 + 30m - 2a`, skew `776 + 120m - 8a`) on the
kit bus `kitG`. Only the jog is concrete, and its boxes are linear in `m`, `a` (`omega`). The bump
of the kit (`jogBump`) is `jogU 1 7`: `X = 420`, latency `1680 = 2·420 + 840`.
-/

set_option linter.unusedSimpArgs false

/-- A straight east lane on row 0 from column `c`, 15 periods long. -/
def laneRay (c : ℤ) : LGate 1 1 := LGate.rayL ⟨.east, (0, c), 0⟩ 15 (by norm_num)

lemma laneRay_out (c : ℤ) : (laneRay c).out 0 = ⟨.east, (0, c + 30), 0⟩ := by
  simp [laneRay, LGate.rayL, Port.advance, Direction.delta]

/-- The concrete bus of the kit. -/
def kitG : BusGeom where
  P   := 408
  A₁  := 300
  A₂  := 100
  hA₁ := by norm_num
  hA₂ := by norm_num
  hP  := by norm_num
  σ   := 840
  hσ  := ⟨14, rfl⟩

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

/-- The jog, 60 columns along the lane. -/
def jogP (m a : ℕ) (hm : 1 ≤ m) (ha : 2 ≤ a) (ha' : a ≤ 14) : LGate 1 1 :=
  (jog m a hm ha ha').translate (-71, 60)

lemma jogP_inp (m a hm ha ha') : (jogP m a hm ha ha').inp 0 = ⟨.east, (0, 60), 0⟩ := by
  rw [jogP, LGate.translate_inp, jog_inp]; rfl

lemma jogP_out (m a hm ha ha') :
    (jogP m a hm ha ha').out 0 = ⟨.east, (0, 332 + 4 * (a : ℤ)), 0⟩ := by
  rw [jogP, LGate.translate_out, jog_out]
  simp only [Port.translate, Port.mk.injEq, true_and, and_true]
  ext <;> simp; ring

lemma jogP_latency (m a hm ha ha') : (jogP m a hm ha ha').latency = 1320 + 120 * m := by
  rw [jogP, LGate.translate_latency, jog_latency]

lemma jogP_period (m a hm ha ha') : (jogP m a hm ha ha').period = Kit.period := by
  rw [jogP, LGate.translate_period, jog, LGate.seq_period, upBend, LGate.seq_period,
    LGate.translate_period, neD_period, enTile_shape.2.2.2.2.2, LGate.translate_period, downBend,
    LGate.seq_period, esD_period, LGate.translate_period, seTile_shape.2.2.2.2.2]
  simp only [Nat.lcm_self]

attribute [layout] jogP jog jogSpec List.append_nil

section
variable (m a : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 2) (ha : 2 ≤ a) (ha' : a ≤ 14)
include hm'

def leadSpecU : LGate.SeqSpec (laneRay 0) (jogP m a hm ha ha') where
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
def leadJogU : LGate 1 1 := (laneRay 0).seq (jogP m a hm ha ha') (leadSpecU m a hm hm' ha ha')

def tailSpecU : LGate.SeqSpec (leadJogU m a hm hm' ha ha') (laneRay (362 + 4 * a)) where
  M := Kit.ships
  wire j := by
    rw [fin1_eq j 0, leadJogU, LGate.seq_out, jogP_out]
    simp only [laneRay, LGate.rayL, Port.advance, Direction.delta, Matrix.cons_val_fin_one,
      Port.mk.injEq, true_and, and_true, LGate.free_inp, LGate.free_out, LGate.free_procs, LGate.free_latency, LGate.free_tight, LGate.free_fn]
    ext <;> simp; ring
  div₂₁ := one_dvd _
  div₁M := by show Nat.lcm 1 (jogP m a hm ha ha').period ∣ 4 * Kit.ships; rw [jogP_period]; decide
  div₂M := one_dvd _
  div₁₂ := by show Nat.lcm 1 (jogP m a hm ha ha').period ∣ 4 * Kit.ships; rw [jogP_period]; decide
  sep_bodies := by simp [laneRay, LGate.rayL, BoxesSep]
  sep_proc₁ := by simp [laneRay, LGate.rayL, BoxesSep]
  sep_proc₂ := by
    show BoxesSep (([] : List BoundingBox) ++ (jogP m a hm ha ha').tight) _
    layout_close [laneRay, LGate.rayL]
  sep_w₁ j := by
    rw [fin1_eq j 0]
    show BoxesSep (([] : List BoundingBox) ++ (jogP m a hm ha ha').tight)
      [((jogP m a hm ha ha').out 0).corridor Kit.ships]
    rw [jogP_out]; layout_close
  sep_w₂ j := by simp [laneRay, LGate.rayL, BoxesSep]

/-- **The delay unit.** A jog of height `164 + 30m - 2a` between two rays, as a
    lane unit of the kit bus. -/
def jogU : LaneUnit kitG where
  g := (leadJogU m a hm hm' ha ha').seq (laneRay (362 + 4 * a)) (tailSpecU m a hm hm' ha ha')
  X := 392 + 4 * a
  hinp i := by
    rw [fin1_eq i 0]; show (laneRay 0).inp 0 = _
    simp [laneRay, LGate.rayL, BusGeom.lane]
  hout i := by
    rw [fin1_eq i 0]; show (laneRay (362 + 4 * a)).out 0 = _
    rw [laneRay_out]; simp [BusGeom.lane]; ring
  hper := by
    show Nat.lcm (Nat.lcm 1 (jogP m a hm ha ha').period) 1 ∣ Kit.period
    rw [jogP_period]; decide
  hlat := by
    show Kit.period ∣ (4 * Kit.ships + 4 * Kit.ships + (jogP m a hm ha ha').latency) + 4 * Kit.ships + 4 * Kit.ships
    rw [jogP_latency]; exact ⟨26 + 2 * m, by simp only [consts]; ring⟩
  hfn := rfl
  htight := by
    layout_close [seq_tight, leadJogU, laneRay, LGate.rayL, LGate.free_tight, BusGeom.TightOK,
      BusGeom.RowsOK, kitG]
  hprocs := by
    layout_close [seq_procs, seq_tight, leadJogU, LGate.SeqSpec.corridors, leadSpecU, tailSpecU,
      laneRay, LGate.rayL, LGate.seq_out, jogP_out, LGate.free_procs, LGate.free_tight,
      BusGeom.ProcOK, BusGeom.Band, BusGeom.RowsOK, kitG, Prod.fst_add, Prod.snd_add]

lemma jogU_X : (jogU m a hm hm' ha ha').X = 392 + 4 * a := rfl

/-- The unit costs `776 + 120m - 8a` over a straight lane. -/
lemma jogU_skew : (jogU m a hm hm' ha ha').skew = 776 + 120 * (m : ℤ) - 8 * a := by
  have h : (jogU m a hm hm' ha ha').g.latency = 1560 + 120 * m := by
    show (4 * Kit.ships + 4 * Kit.ships + (jogP m a hm ha ha').latency) + 4 * Kit.ships + 4 * Kit.ships = _
    rw [jogP_latency]; simp only [consts]; ring
  rw [LaneUnit.skew, h, jogU_X]; push_cast; ring

end

/-- **The bump**: `jogU 1 7` as a width-1 standard block of the kit bus. -/
def jogBump : StdBlock kitG 1 where
  __ := (jogU 1 7 le_rfl (by norm_num) (by norm_num) (by norm_num)).toBlock
  k := 1
  hlat := by
    show (4 * Kit.ships + 4 * Kit.ships + (jogP 1 7 _ _ _).latency) + 4 * Kit.ships + 4 * Kit.ships = _
    rw [jogP_latency]; rfl
  hX := ⟨14, rfl⟩
