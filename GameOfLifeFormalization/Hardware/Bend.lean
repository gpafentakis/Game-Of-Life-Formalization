import GameOfLifeFormalization.Hardware.Combinators
import GameOfLifeFormalization.Hardware.Mirror
import GameOfLifeFormalization.Hardware.Primitives

/-!
# Bends: moving a lane up or down by any even height

Two turn tiles joined by a vertical lane, proved for all heights at once: `upBend m a` leaves at row
`-(134 + 30m - 2a)`, `downBend m b` at row `136 + 30m + 2b` (`m ≥ 1` stretches of 15 periods, a
delay `4a` or `4b ≤ 56` slides a turn along its lane), so every even height from 136 (up) or 166
(down) is reached. Both take `600 + 60m` generations (`upBend_latency`, `downBend_latency`).
Separations are linear (`omega`, after `decide` on the four tile orientations); `jog` is an up bend
followed by a down bend.
-/

namespace LGate

variable {n m : ℕ}

@[simp] lemma translate_inp (g : LGate n m) (T) (i) : (g.translate T).inp i = (g.inp i).translate T := rfl
@[simp] lemma translate_out (g : LGate n m) (T) (j) : (g.translate T).out j = (g.out j).translate T := rfl
@[simp] lemma translate_tight (g : LGate n m) (T) :
    (g.translate T).tight = g.tight.map (·.translate T) := rfl
@[simp] lemma translate_procs (g : LGate n m) (T) :
    (g.translate T).procs = g.procs.map (·.translate T) := rfl
@[simp] lemma translate_latency (g : LGate n m) (T) : (g.translate T).latency = g.latency := rfl
@[simp] lemma translate_period (g : LGate n m) (T) : (g.translate T).period = g.period := rfl
@[simp] lemma delay_inp (g : LGate n m) (k s i) : (g.delay k s).inp i = (g.inp i).later k := rfl
@[simp] lemma delay_out (g : LGate n m) (k s j) : (g.delay k s).out j = (g.out j).later k := rfl
@[simp] lemma delay_procs (g : LGate n m) (k s) :
    (g.delay k s).procs = g.procs ++ (g.tight ++ s.outs) := rfl
@[simp] lemma delay_latency (g : LGate n m) (k s) : (g.delay k s).latency = g.latency := rfl
@[simp] lemma delay_period (g : LGate n m) (k s) : (g.delay k s).period = g.period := rfl
@[simp] lemma seq_inp {k : ℕ} (g₁ : LGate n k) (g₂ : LGate k m) (s i) : (g₁.seq g₂ s).inp i = g₁.inp i := rfl
@[simp] lemma seq_out {k : ℕ} (g₁ : LGate n k) (g₂ : LGate k m) (s j) : (g₁.seq g₂ s).out j = g₂.out j := rfl
@[simp] lemma seq_latency {k : ℕ} (g₁ : LGate n k) (g₂ : LGate k m) (s) :
    (g₁.seq g₂ s).latency = g₁.latency + 4 * s.M + g₂.latency := rfl
lemma seq_period {k : ℕ} (g₁ : LGate n k) (g₂ : LGate k m) (s) :
    (g₁.seq g₂ s).period = Nat.lcm g₁.period g₂.period := rfl

end LGate

/-- A free-flying LWSS lane from port `p`, `n` periods long. -/
def LGate.rayL (p : Port) (n : ℕ) (hn : 1 ≤ n) : LGate 1 1 :=
  free (![p]) (![p.advance n]) id (4*n) ([p.corridor n])
    (fun x => by
      rw [signals_one, Finset.union_empty]
      cases x 0
      exacts [StaysIn.empty, Port.ship_staysIn _ n])
    (fun x => by
      rw [signals_one, signals_one, Finset.union_empty, Finset.empty_union]
      cases hx : x 0 <;> simp only [id_eq, hx, if_true, if_false, Bool.false_eq_true]
      exacts [dead_stays_dead ∅ _ rfl, Port.ship_travels _])

/-- Turn tile: east in, north out (`turnGate` itself). -/
abbrev enTile : LGate 1 1 := turnGate
/-- Turn tile: north in, east out. -/
def neTile : LGate 1 1 := turnGate.reflect.rotate
/-- Turn tile: east in, south out. -/
def esTile : LGate 1 1 := turnGate.reflect
/-- Turn tile: south in, east out. -/
def seTile : LGate 1 1 := turnGate.rotate.rotate.rotate

lemma enTile_shape : enTile.inp 0 = ⟨.east, (71, 0), 0⟩ ∧ enTile.out 0 = ⟨.north, (11, 71), 0⟩ ∧
    enTile.tight = [⟨36, 147, 47, 138⟩] ∧ enTile.procs = [⟨4, 150, -3, 141⟩] ∧
    enTile.latency = Kit.latency ∧ enTile.period = Kit.period := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
lemma neTile_shape : neTile.inp 0 = ⟨.north, (1, -75), 2⟩ ∧ neTile.out 0 = ⟨.east, (-75, -12), 2⟩ ∧
    neTile.tight = [⟨-138, -47, -147, -36⟩] ∧ neTile.procs = [⟨-141, 3, -150, -4⟩] ∧
    neTile.latency = Kit.latency ∧ neTile.period = Kit.period := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
lemma esTile_shape : esTile.inp 0 = ⟨.east, (-75, -1), 2⟩ ∧ esTile.out 0 = ⟨.south, (-12, 75), 2⟩ ∧
    esTile.tight = [⟨-147, -36, 47, 138⟩] ∧ esTile.procs = [⟨-150, -4, -3, 141⟩] ∧
    esTile.latency = Kit.latency ∧ esTile.period = Kit.period := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
lemma seTile_shape : seTile.inp 0 = ⟨.south, (0, -71), 0⟩ ∧ seTile.out 0 = ⟨.east, (71, -11), 0⟩ ∧
    seTile.tight = [⟨47, 138, -147, -36⟩] ∧ seTile.procs = [⟨-3, 141, -150, -4⟩] ∧
    seTile.latency = Kit.latency ∧ seTile.period = Kit.period := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma fin1_eq (i j : Fin 1) : i = j := Subsingleton.elim i j

attribute [layout] BoxesSep List.map_cons List.map_nil List.cons_append List.nil_append
  List.forall_mem_cons List.not_mem_nil false_implies implies_true forall_const and_true
  LGate.DelaySpec.outs List.ofFn_succ List.ofFn_zero Fin.isValue Matrix.cons_val_zero BoxSep
  BoundingBox.translate Port.corridor Port.later Port.translate Port.advance ShipBox Direction.delta
  Prod.mk_add_mk Prod.smul_mk smul_eq_mul

/-- The north-to-east turn, delayed by `2 + 4a` generations (lag 0 on both ports). -/
def neDelaySpec (a : ℕ) (ha : a ≤ 14) : neTile.DelaySpec (2 + 4 * a) :=
  .one (1 + a) (by omega) (by rw [neTile_shape.1, neTile_shape.2.2.1]; layout_close)
    (by rw [neTile_shape.2.1, neTile_shape.2.2.1]; layout_close)

def neD (a : ℕ) (ha : a ≤ 14) : LGate 1 1 := neTile.delay (2 + 4 * a) (neDelaySpec a ha)

/-- A lag-2 port delayed by `2 + 4a` generations. -/
lemma later_lag2 (d : Direction) (x : ℤ × ℤ) (a : ℕ) :
    (⟨d, x, 2⟩ : Port).later (2 + 4 * a) = ⟨d, x + ((1 + a : ℕ) : ℤ) • d.delta, 0⟩ := by
  simp only [Port.later, Port.mk.injEq, true_and]
  exact ⟨by rw [show (2 + (2 + 4 * a)) / 4 = 1 + a by omega], by omega⟩

lemma neD_inp (a : ℕ) (ha : a ≤ 14) : (neD a ha).inp 0 = ⟨.north, (-1 - 2 * a, -75), 0⟩ := by
  rw [neD, LGate.delay_inp, neTile_shape.1, later_lag2]
  simp only [Direction.delta, Port.mk.injEq, true_and, and_true]; ext <;> simp <;> ring

lemma neD_out (a : ℕ) (ha : a ≤ 14) : (neD a ha).out 0 = ⟨.east, (-75, -10 + 2 * a), 0⟩ := by
  rw [neD, LGate.delay_out, neTile_shape.2.1, later_lag2]
  simp only [Direction.delta, Port.mk.injEq, true_and, and_true]; ext <;> simp <;> ring

lemma neD_period (a ha) : (neD a ha).period = Kit.period := neTile_shape.2.2.2.2.2
lemma neD_tight (a ha) : (neD a ha).tight = [⟨-138, -47, -147, -36⟩] := neTile_shape.2.2.1
lemma neD_procs (a ha) : (neD a ha).procs =
    [⟨-141, 3, -150, -4⟩, ⟨-138, -47, -147, -36⟩, (⟨.east, (-75, -12), 2⟩ : Port).corridor (1 + a)] := by
  rw [neD, LGate.delay_procs, neTile_shape.2.2.2.1, neTile_shape.2.2.1]
  simp [LGate.DelaySpec.outs, neDelaySpec, LGate.DelaySpec.one, LGate.DelaySpec.one, neTile_shape.2.1]

attribute [layout] neD_tight neD_procs enTile_shape

/-- Where the second turn of an upward bend is placed. -/
def upShift (m a : ℕ) : ℤ × ℤ := (12 + 2 * (a : ℤ) - 30 * m, 146)

def upSpec (m a : ℕ) (hm : 1 ≤ m) (ha : a ≤ 14) :
    LGate.SeqSpec enTile ((neD a ha).translate (upShift m a)) where
  M := Kit.ships * m
  wire j := by
    rw [fin1_eq j 0, enTile_shape.2.1, LGate.translate_inp, neD_inp]
    simp only [Port.advance, Port.translate, upShift, Direction.delta, Port.mk.injEq, true_and,
      and_true]
    ext <;> simp <;> ring
  div₂₁ := by simp [neD, neTile_shape.2.2.2.2.2, enTile_shape.2.2.2.2.1]
  div₁M := by rw [enTile_shape.2.2.2.2.2]; exact ⟨m, by (simp only [consts]; ring)⟩
  div₂M := by simp only [LGate.translate_period, neD, LGate.delay_period, neTile_shape.2.2.2.2.2];
              exact ⟨m, by (simp only [consts]; ring)⟩
  div₁₂ := by simp [neD, neTile_shape.2.2.2.2.1, enTile_shape.2.2.2.2.2]
  sep_bodies := by layout_close [LGate.translate_tight, upShift]
  sep_proc₁ := by layout_close [LGate.translate_tight, upShift]
  sep_proc₂ := by layout_close [LGate.translate_procs, upShift]
  sep_w₁ j := by rw [fin1_eq j 0]; layout_close
  sep_w₂ j := by rw [fin1_eq j 0]; layout_close [LGate.translate_tight, upShift]

/-- An east lane lifted by `134 + 30m - 2a` rows (input port at `(71, 0)`). -/
def upBend (m a : ℕ) (hm : 1 ≤ m) (ha : a ≤ 14) : LGate 1 1 :=
  enTile.seq ((neD a ha).translate (upShift m a)) (upSpec m a hm ha)

lemma upBend_out (m a hm ha) :
    (upBend m a hm ha).out 0 = ⟨.east, (-63 + 2 * (a : ℤ) - 30 * m, 136 + 2 * (a : ℤ)), 0⟩ := by
  rw [upBend, LGate.seq_out, LGate.translate_out, neD_out]
  simp only [Port.translate, upShift, Port.mk.injEq, true_and, and_true]
  ext <;> simp <;> ring

lemma upBend_latency (m a hm ha) : (upBend m a hm ha).latency = 600 + 60 * m := by
  show Kit.latency + 4 * (Kit.ships * m) + Kit.latency = _; (simp only [consts]; ring)

/-- The east-to-south turn, delayed by `2 + 4b` generations (lag 0 on both ports). -/
def esDelaySpec (b : ℕ) (hb : b ≤ 14) : esTile.DelaySpec (2 + 4 * b) :=
  .one (1 + b) (by omega) (by rw [esTile_shape.1, esTile_shape.2.2.1]; layout_close)
    (by rw [esTile_shape.2.1, esTile_shape.2.2.1]; layout_close)

def esD (b : ℕ) (hb : b ≤ 14) : LGate 1 1 := esTile.delay (2 + 4 * b) (esDelaySpec b hb)

lemma esD_inp (b : ℕ) (hb : b ≤ 14) : (esD b hb).inp 0 = ⟨.east, (-75, 1 + 2 * b), 0⟩ := by
  rw [esD, LGate.delay_inp, esTile_shape.1, later_lag2]
  simp only [Direction.delta, Port.mk.injEq, true_and, and_true]; ext <;> simp <;> ring

lemma esD_out (b : ℕ) (hb : b ≤ 14) : (esD b hb).out 0 = ⟨.south, (-10 + 2 * b, 75), 0⟩ := by
  rw [esD, LGate.delay_out, esTile_shape.2.1, later_lag2]
  simp only [Direction.delta, Port.mk.injEq, true_and, and_true]; ext <;> simp <;> ring

lemma esD_tight (b hb) : (esD b hb).tight = [⟨-147, -36, 47, 138⟩] := esTile_shape.2.2.1
lemma esD_procs (b hb) : (esD b hb).procs =
    [⟨-150, -4, -3, 141⟩, ⟨-147, -36, 47, 138⟩, (⟨.south, (-12, 75), 2⟩ : Port).corridor (1 + b)] := by
  rw [esD, LGate.delay_procs, esTile_shape.2.2.2.1, esTile_shape.2.2.1]
  simp [LGate.DelaySpec.outs, esDelaySpec, LGate.DelaySpec.one, LGate.DelaySpec.one, esTile_shape.2.1]

lemma esD_latency (b hb) : (esD b hb).latency = Kit.latency := esTile_shape.2.2.2.2.1
lemma esD_period (b hb) : (esD b hb).period = Kit.period := esTile_shape.2.2.2.2.2

attribute [layout] esD_tight esD_procs esD_out seTile_shape

/-- Where the second turn of a downward bend is placed. -/
def downShift (m b : ℕ) : ℤ × ℤ := (-10 + 2 * (b : ℤ) + 30 * m, 146)

def downSpec (m b : ℕ) (hm : 1 ≤ m) (hb : b ≤ 14) :
    LGate.SeqSpec (esD b hb) (seTile.translate (downShift m b)) where
  M := Kit.ships * m
  wire j := by
    rw [fin1_eq j 0, esD_out, LGate.translate_inp, seTile_shape.1]
    simp only [Port.advance, Port.translate, downShift, Direction.delta, Port.mk.injEq,
      true_and, and_true]
    ext <;> simp <;> ring
  div₂₁ := by rw [LGate.translate_period, seTile_shape.2.2.2.2.2, esD_latency]; exact dvd_mul_left _ _
  div₁M := by rw [esD_period]; exact ⟨m, by (simp only [consts]; ring)⟩
  div₂M := by rw [LGate.translate_period, seTile_shape.2.2.2.2.2]; exact ⟨m, by (simp only [consts]; ring)⟩
  div₁₂ := by rw [LGate.translate_latency, seTile_shape.2.2.2.2.1, esD_period]; exact dvd_mul_left _ _
  sep_bodies := by layout_close [LGate.translate_tight, downShift]
  sep_proc₁ := by layout_close [LGate.translate_tight, downShift]
  sep_proc₂ := by layout_close [LGate.translate_procs, downShift]
  sep_w₁ j := by rw [fin1_eq j 0]; layout_close
  sep_w₂ j := by rw [fin1_eq j 0]; layout_close [LGate.translate_tight, downShift]

/-- An east lane lowered by `136 + 30m + 2b` rows (input port at `(-75, 1 + 2b)`). -/
def downBend (m b : ℕ) (hm : 1 ≤ m) (hb : b ≤ 14) : LGate 1 1 :=
  (esD b hb).seq (seTile.translate (downShift m b)) (downSpec m b hm hb)

lemma downBend_inp (m b hm hb) : (downBend m b hm hb).inp 0 = ⟨.east, (-75, 1 + 2 * b), 0⟩ :=
  esD_inp b hb

lemma downBend_out (m b hm hb) :
    (downBend m b hm hb).out 0 = ⟨.east, (61 + 2 * (b : ℤ) + 30 * m, 135), 0⟩ := by
  rw [downBend, LGate.seq_out, LGate.translate_out, seTile_shape.2.1]
  simp only [Port.translate, downShift, Port.mk.injEq, true_and, and_true]
  ext <;> simp <;> ring

lemma downBend_latency (m b hm hb) : (downBend m b hm hb).latency = 600 + 60 * m := by
  show Kit.latency + 4 * (Kit.ships * m) + Kit.latency = _; (simp only [consts]; ring)

/-- Where the downward bend of a jog is placed: its input is 15 periods
    after the output of the upward bend. -/
def jogShift (m a : ℕ) : ℤ × ℤ :=
  (-63 + 2 * (a : ℤ) - 30 * (m + 1) + 75, 136 + 2 * (a : ℤ) + 30 - (1 + 2 * (14 - a : ℕ)))

/-- The procs of a sequential composition, unfolded. -/
lemma seq_procs {n k m : ℕ} (g₁ : LGate n k) (g₂ : LGate k m) (s : LGate.SeqSpec g₁ g₂) :
    (g₁.seq g₂ s).procs = (g₁.procs ++ g₂.tight) ++ (g₁.tight ++ (s.corridors ++ g₂.tight)) ++
      (g₁.tight ++ g₂.procs) := rfl
lemma seq_tight {n k m : ℕ} (g₁ : LGate n k) (g₂ : LGate k m) (s : LGate.SeqSpec g₁ g₂) :
    (g₁.seq g₂ s).tight = g₁.tight ++ g₂.tight := rfl

attribute [layout] upBend downBend LGate.translate_tight LGate.translate_procs seq_tight seq_procs
  LGate.SeqSpec.corridors upSpec downSpec neD_out upShift downShift jogShift List.map_append
  upBend_out LGate.seq_out LGate.translate_out

def jogSpec (m a : ℕ) (hm : 1 ≤ m) (ha : 2 ≤ a) (ha' : a ≤ 14) :
    LGate.SeqSpec (upBend (m + 1) a (by omega) ha')
      ((downBend m (14 - a) hm (by omega)).translate (jogShift m a)) where
  M := Kit.ships
  wire j := by
    rw [fin1_eq j 0, upBend_out, LGate.translate_inp, downBend_inp]
    simp only [Port.advance, Port.translate, jogShift, Direction.delta, Port.mk.injEq,
      true_and, and_true]
    ext <;> simp
  div₂₁ := by
    rw [upBend_latency]
    exact (dvd_trans (by decide : Nat.lcm 60 Kit.period ∣ Kit.period) ⟨10 + (m + 1), by (simp only [consts]; ring)⟩ :
      Nat.lcm 60 Kit.period ∣ 600 + 60 * (m + 1))
  div₁M := (by decide : Nat.lcm 60 Kit.period ∣ 4 * Kit.ships)
  div₂M := (by decide : Nat.lcm 60 Kit.period ∣ 4 * Kit.ships)
  div₁₂ := by
    rw [LGate.translate_latency, downBend_latency]
    exact (dvd_trans (by decide : Nat.lcm 60 Kit.period ∣ Kit.period) ⟨10 + m, by (simp only [consts]; ring)⟩ :
      Nat.lcm 60 Kit.period ∣ 600 + 60 * m)
  sep_bodies := by simp only [layout]; layout_close
  sep_proc₁ := by simp only [layout]; layout_close
  sep_proc₂ := by simp only [layout]; layout_close
  sep_w₁ j := by rw [fin1_eq j 0]; simp only [layout]; layout_close
  sep_w₂ j := by rw [fin1_eq j 0]; simp only [layout]; layout_close

/-- **Jog**: a lane that rises by `164 + 30m - 2a` rows and comes back down.
    Same row in and out; it trails a straight lane by `4·(164 + 30m - 2a) + 120`. -/
def jog (m a : ℕ) (hm : 1 ≤ m) (ha : 2 ≤ a) (ha' : a ≤ 14) : LGate 1 1 :=
  (upBend (m + 1) a (by omega) ha').seq _ (jogSpec m a hm ha ha')

lemma jog_inp (m a hm ha ha') : (jog m a hm ha ha').inp 0 = ⟨.east, (71, 0), 0⟩ := enTile_shape.1

lemma jog_out (m a hm ha ha') :
    (jog m a hm ha ha').out 0 = ⟨.east, (71, 300 + 4 * (a : ℤ) - 28), 0⟩ := by
  rw [jog, LGate.seq_out, LGate.translate_out, downBend_out]
  simp only [Port.translate, jogShift, Port.mk.injEq, true_and, and_true]
  have : ((14 - a : ℕ) : ℤ) = 14 - a := by omega
  ext <;> simp [this] <;> ring

lemma jog_latency (m a hm ha ha') : (jog m a hm ha ha').latency = 1320 + 120 * m := by
  rw [jog, LGate.seq_latency, upBend_latency, LGate.translate_latency, downBend_latency]
  show 600 + 60 * (m + 1) + 4 * Kit.ships + (600 + 60 * m) = _; (simp only [consts]; ring)
