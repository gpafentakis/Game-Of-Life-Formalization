import GameOfLifeFormalization.Hardware.Combinators
import GameOfLifeFormalization.Hardware.Mirror
import GameOfLifeFormalization.Hardware.Primitives

/-!
# Bends: moving a lane up or down by any even height

Two turn tiles joined by a vertical lane, proved for all heights at once: `upBend m a` rises by
`162 + 30m - 2a`, `downBend m b` drops by `162 + 30m + 2b` (`m` stretches of 15 periods, a delay
`4a` or `4b ≤ 56` slides a turn along its lane). A turn leaves its ship two generations into the
period, so the vertical lane runs at lag 2 and the second turn, mirrored, brings it back to lag 0.
Both take `840 + 60m` generations (`upBend_latency`, `downBend_latency`). Separations are linear
(`omega`, after `decide` on the four tile orientations); `jog` is an up bend followed by a down
bend.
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

lemma enTile_shape : enTile.inp 0 = ⟨.east, (71, 0), 0⟩ ∧ enTile.out 0 = ⟨.north, (-15, 71), 2⟩ ∧
    enTile.tight = [⟨15, 78, 53, 109⟩, ⟨79, 148, 2, 94⟩] ∧ enTile.procs = [⟨-23, 151, -3, 112⟩] ∧
    enTile.latency = turnLatency ∧ enTile.period = Kit.period := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
lemma neTile_shape : neTile.inp 0 = ⟨.north, (1, -75), 2⟩ ∧ neTile.out 0 = ⟨.east, (-75, 16), 0⟩ ∧
    neTile.tight = [⟨-109, -53, -78, -15⟩, ⟨-94, -2, -148, -79⟩] ∧
    neTile.procs = [⟨-112, 3, -151, 23⟩] ∧
    neTile.latency = turnLatency ∧ neTile.period = Kit.period := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
lemma esTile_shape : esTile.inp 0 = ⟨.east, (-75, -1), 2⟩ ∧ esTile.out 0 = ⟨.south, (16, 75), 0⟩ ∧
    esTile.tight = [⟨-78, -15, 53, 109⟩, ⟨-148, -79, 2, 94⟩] ∧ esTile.procs = [⟨-151, 23, -3, 112⟩] ∧
    esTile.latency = turnLatency ∧ esTile.period = Kit.period := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
lemma seTile_shape : seTile.inp 0 = ⟨.south, (0, -71), 0⟩ ∧ seTile.out 0 = ⟨.east, (71, 15), 2⟩ ∧
    seTile.tight = [⟨53, 109, -78, -15⟩, ⟨2, 94, -148, -79⟩] ∧ seTile.procs = [⟨-3, 112, -151, 23⟩] ∧
    seTile.latency = turnLatency ∧ seTile.period = Kit.period := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma fin1_eq (i j : Fin 1) : i = j := Subsingleton.elim i j

attribute [layout] BoxesSep List.map_cons List.map_nil List.cons_append List.nil_append
  List.forall_mem_cons List.not_mem_nil false_implies implies_true forall_const and_true
  LGate.DelaySpec.outs List.ofFn_succ List.ofFn_zero Fin.isValue Matrix.cons_val_zero BoxSep
  BoundingBox.translate Port.corridor Port.later Port.translate Port.advance ShipBox Direction.delta
  Prod.mk_add_mk Prod.smul_mk smul_eq_mul

/-- The north-to-east turn, delayed by `4a` generations (lag 2 in, lag 0 out). -/
def neDelaySpec (a : ℕ) (ha : a ≤ 14) : neTile.DelaySpec (4 * a) :=
  .one a le_rfl (by rw [neTile_shape.1, neTile_shape.2.2.1]; layout_close)
    (by rw [neTile_shape.2.1, neTile_shape.2.2.1]; layout_close)

def neD (a : ℕ) (ha : a ≤ 14) : LGate 1 1 := neTile.delay (4 * a) (neDelaySpec a ha)

/-- A port `k` generations later: `r` periods on, at lag `s`, where `l + k = 4r + s`. -/
lemma later_eq (d : Direction) (x : ℤ × ℤ) (l k r s : ℕ) (h : l + k = 4 * r + s) (hs : s < 4) :
    (⟨d, x, l⟩ : Port).later k = ⟨d, x + (r : ℤ) • d.delta, s⟩ := by
  simp only [Port.later, Port.mk.injEq, true_and]
  exact ⟨by rw [show (l + k) / 4 = r by omega], by omega⟩

lemma neD_inp (a : ℕ) (ha : a ≤ 14) : (neD a ha).inp 0 = ⟨.north, (1 - 2 * a, -75), 2⟩ := by
  rw [neD, LGate.delay_inp, neTile_shape.1, later_eq _ _ 2 _ a 2 (by omega) (by omega)]
  simp only [Direction.delta, Port.mk.injEq, true_and, and_true]; ext <;> simp <;> ring

lemma neD_out (a : ℕ) (ha : a ≤ 14) : (neD a ha).out 0 = ⟨.east, (-75, 16 + 2 * a), 0⟩ := by
  rw [neD, LGate.delay_out, neTile_shape.2.1, later_eq _ _ 0 _ a 0 (by omega) (by omega)]
  simp only [Direction.delta, Port.mk.injEq, true_and, and_true]; ext <;> simp <;> ring

lemma neD_period (a ha) : (neD a ha).period = Kit.period := neTile_shape.2.2.2.2.2
lemma neD_tight (a ha) : (neD a ha).tight = [⟨-109, -53, -78, -15⟩, ⟨-94, -2, -148, -79⟩] :=
  neTile_shape.2.2.1
lemma neD_procs (a ha) : (neD a ha).procs =
    [⟨-112, 3, -151, 23⟩, ⟨-109, -53, -78, -15⟩, ⟨-94, -2, -148, -79⟩,
      (⟨.east, (-75, 16), 0⟩ : Port).corridor a] := by
  rw [neD, LGate.delay_procs, neTile_shape.2.2.2.1, neTile_shape.2.2.1]
  simp [LGate.DelaySpec.outs, neDelaySpec, LGate.DelaySpec.one, neTile_shape.2.1]

attribute [layout] neD_tight neD_procs enTile_shape

/-- Where the second turn of an upward bend is placed. -/
def upShift (m a : ℕ) : ℤ × ℤ := (-16 + 2 * (a : ℤ) - 30 * m, 146)

def upSpec (m a : ℕ) (hm : 2 ≤ m) (ha : a ≤ 14) :
    LGate.SeqSpec enTile ((neD a ha).translate (upShift m a)) where
  M := Kit.ships * m
  wire j := by
    rw [fin1_eq j 0, enTile_shape.2.1, LGate.translate_inp, neD_inp]
    simp only [Port.advance, Port.translate, upShift, Direction.delta, Port.mk.injEq, true_and,
      and_true]
    ext <;> simp <;> ring
  div₂₁ := by simp only [LGate.translate_period, neD_period, enTile_shape.2.2.2.2.1]; decide
  div₁M := by rw [enTile_shape.2.2.2.2.2]; exact ⟨m, by (simp only [consts]; ring)⟩
  div₂M := by simp only [LGate.translate_period, neD_period]; exact ⟨m, by (simp only [consts]; ring)⟩
  div₁₂ := by simp only [LGate.translate_latency, neD, LGate.delay_latency, neTile_shape.2.2.2.2.1,
    enTile_shape.2.2.2.2.2]; decide
  sep_bodies := by layout_close [LGate.translate_tight, upShift]
  sep_proc₁ := by layout_close [LGate.translate_tight, upShift]
  sep_proc₂ := by layout_close [LGate.translate_procs, upShift]
  sep_w₁ j := by rw [fin1_eq j 0]; layout_close
  sep_w₂ j := by rw [fin1_eq j 0]; layout_close [LGate.translate_tight, upShift]

/-- An east lane lifted by `162 + 30m - 2a` rows (input port at `(71, 0)`). -/
def upBend (m a : ℕ) (hm : 2 ≤ m) (ha : a ≤ 14) : LGate 1 1 :=
  enTile.seq ((neD a ha).translate (upShift m a)) (upSpec m a hm ha)

lemma upBend_out (m a hm ha) :
    (upBend m a hm ha).out 0 = ⟨.east, (-91 + 2 * (a : ℤ) - 30 * m, 162 + 2 * (a : ℤ)), 0⟩ := by
  rw [upBend, LGate.seq_out, LGate.translate_out, neD_out]
  simp only [Port.translate, upShift, Port.mk.injEq, true_and, and_true]
  ext <;> simp <;> ring

lemma upBend_latency (m a hm ha) : (upBend m a hm ha).latency = 840 + 60 * m := by
  show turnLatency + 4 * (Kit.ships * m) + turnLatency = _; (simp only [consts]; ring)

/-- The east-to-south turn, delayed by `2 + k` generations (`k < 60`): lag 0 in. Its lanes stay
    clear of its bodies for the `⌈(k + 2)/4⌉ ≤ 16` periods the delay takes. -/
def esDelaySpec (k : ℕ) (hk : k < 60) : esTile.DelaySpec (2 + k) :=
  .one ((k + 5) / 4) (by omega) (by rw [esTile_shape.1, esTile_shape.2.2.1]; layout_close)
    (by rw [esTile_shape.2.1, esTile_shape.2.2.1]; layout_close)

/-- The east-to-south turn, delayed by `2 + 4b` generations (lag 0 in, lag 2 out). -/
def esD (b : ℕ) (hb : b ≤ 14) : LGate 1 1 := esTile.delay (2 + 4 * b) (esDelaySpec (4 * b) (by omega))

lemma esD_inp (b : ℕ) (hb : b ≤ 14) : (esD b hb).inp 0 = ⟨.east, (-75, 1 + 2 * b), 0⟩ := by
  rw [esD, LGate.delay_inp, esTile_shape.1, later_eq _ _ 2 _ (1 + b) 0 (by omega) (by omega)]
  simp only [Direction.delta, Port.mk.injEq, true_and, and_true]; ext <;> simp <;> ring

lemma esD_out (b : ℕ) (hb : b ≤ 14) : (esD b hb).out 0 = ⟨.south, (16 + 2 * b, 75), 2⟩ := by
  rw [esD, LGate.delay_out, esTile_shape.2.1, later_eq _ _ 0 _ b 2 (by omega) (by omega)]
  simp only [Direction.delta, Port.mk.injEq, true_and, and_true]; ext <;> simp <;> ring

lemma esD_tight (b hb) : (esD b hb).tight = [⟨-78, -15, 53, 109⟩, ⟨-148, -79, 2, 94⟩] :=
  esTile_shape.2.2.1
lemma esD_procs (b hb) : (esD b hb).procs =
    [⟨-151, 23, -3, 112⟩, ⟨-78, -15, 53, 109⟩, ⟨-148, -79, 2, 94⟩,
      (⟨.south, (16, 75), 0⟩ : Port).corridor (1 + b)] := by
  rw [esD, LGate.delay_procs, esTile_shape.2.2.2.1, esTile_shape.2.2.1]
  simp [LGate.DelaySpec.outs, esDelaySpec, LGate.DelaySpec.one, esTile_shape.2.1]
  rw [show (4 * b + 5) / 4 = 1 + b by omega]

lemma esD_latency (b hb) : (esD b hb).latency = turnLatency := esTile_shape.2.2.2.2.1
lemma esD_period (b hb) : (esD b hb).period = Kit.period := esTile_shape.2.2.2.2.2

/-- The south-to-east turn, delayed by 2 generations (lag 2 in, lag 0 out). -/
def seD : LGate 1 1 :=
  seTile.delay 2 (.one 1 (by omega) (by rw [seTile_shape.1, seTile_shape.2.2.1]; layout_close)
    (by rw [seTile_shape.2.1, seTile_shape.2.2.1]; layout_close))

lemma seD_shape : seD.inp 0 = ⟨.south, (0, -71), 2⟩ ∧ seD.out 0 = ⟨.east, (71, 17), 0⟩ ∧
    seD.tight = [⟨53, 109, -78, -15⟩, ⟨2, 94, -148, -79⟩] ∧
    seD.procs = [⟨-3, 112, -151, 23⟩, ⟨53, 109, -78, -15⟩, ⟨2, 94, -148, -79⟩,
      (⟨.east, (71, 15), 2⟩ : Port).corridor 1] ∧
    seD.latency = turnLatency ∧ seD.period = Kit.period := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

attribute [layout] esD_tight esD_procs esD_out seD_shape

/-- Where the second turn of a downward bend is placed. -/
def downShift (m b : ℕ) : ℤ × ℤ := (16 + 2 * (b : ℤ) + 30 * m, 146)

def downSpec (m b : ℕ) (hm : 1 ≤ m) (hb : b ≤ 14) :
    LGate.SeqSpec (esD b hb) (seD.translate (downShift m b)) where
  M := Kit.ships * m
  wire j := by
    rw [fin1_eq j 0, esD_out, LGate.translate_inp, seD_shape.1]
    simp only [Port.advance, Port.translate, downShift, Direction.delta, Port.mk.injEq,
      true_and, and_true]
    ext <;> simp <;> ring
  div₂₁ := by rw [LGate.translate_period, seD_shape.2.2.2.2.2, esD_latency]; decide
  div₁M := by rw [esD_period]; exact ⟨m, by (simp only [consts]; ring)⟩
  div₂M := by rw [LGate.translate_period, seD_shape.2.2.2.2.2]; exact ⟨m, by (simp only [consts]; ring)⟩
  div₁₂ := by rw [LGate.translate_latency, seD_shape.2.2.2.2.1, esD_period]; decide
  sep_bodies := by layout_close [LGate.translate_tight, downShift]
  sep_proc₁ := by layout_close [LGate.translate_tight, downShift]
  sep_proc₂ := by layout_close [LGate.translate_procs, downShift]
  sep_w₁ j := by rw [fin1_eq j 0]; layout_close
  sep_w₂ j := by rw [fin1_eq j 0]; layout_close [LGate.translate_tight, downShift]

/-- An east lane lowered by `162 + 30m + 2b` rows (input port at `(-75, 1 + 2b)`). -/
def downBend (m b : ℕ) (hm : 1 ≤ m) (hb : b ≤ 14) : LGate 1 1 :=
  (esD b hb).seq (seD.translate (downShift m b)) (downSpec m b hm hb)

lemma downBend_inp (m b hm hb) : (downBend m b hm hb).inp 0 = ⟨.east, (-75, 1 + 2 * b), 0⟩ :=
  esD_inp b hb

lemma downBend_out (m b hm hb) :
    (downBend m b hm hb).out 0 = ⟨.east, (87 + 2 * (b : ℤ) + 30 * m, 163), 0⟩ := by
  rw [downBend, LGate.seq_out, LGate.translate_out, seD_shape.2.1]
  simp only [Port.translate, downShift, Port.mk.injEq, true_and, and_true]
  ext <;> simp <;> ring

lemma downBend_latency (m b hm hb) : (downBend m b hm hb).latency = 840 + 60 * m := by
  show turnLatency + 4 * (Kit.ships * m) + turnLatency = _; (simp only [consts]; ring)

/-- Where the downward bend of a jog is placed: its input is 15 periods
    after the output of the upward bend. -/
def jogShift (m a : ℕ) : ℤ × ℤ :=
  (-91 + 2 * (a : ℤ) - 30 * (m + 1) + 75, 162 + 2 * (a : ℤ) + 30 - (1 + 2 * (15 - a : ℕ)))

/-- The procs of a sequential composition, unfolded. -/
lemma seq_procs {n k m : ℕ} (g₁ : LGate n k) (g₂ : LGate k m) (s : LGate.SeqSpec g₁ g₂) :
    (g₁.seq g₂ s).procs = (g₁.procs ++ g₂.tight) ++ (g₁.tight ++ (s.corridors ++ g₂.tight)) ++
      (g₁.tight ++ g₂.procs) := rfl
lemma seq_tight {n k m : ℕ} (g₁ : LGate n k) (g₂ : LGate k m) (s : LGate.SeqSpec g₁ g₂) :
    (g₁.seq g₂ s).tight = g₁.tight ++ g₂.tight := rfl

attribute [layout] upBend downBend LGate.translate_tight LGate.translate_procs seq_tight seq_procs
  LGate.SeqSpec.corridors upSpec downSpec neD_out upShift downShift jogShift List.map_append
  upBend_out LGate.seq_out LGate.translate_out

def jogSpec (m a : ℕ) (hm : 1 ≤ m) (ha : 3 ≤ a) (ha' : a ≤ 14) :
    LGate.SeqSpec (upBend (m + 1) a (by omega) ha')
      ((downBend m (15 - a) hm (by omega)).translate (jogShift m a)) where
  M := Kit.ships
  wire j := by
    rw [fin1_eq j 0, upBend_out, LGate.translate_inp, downBend_inp]
    simp only [Port.advance, Port.translate, jogShift, Direction.delta, Port.mk.injEq,
      true_and, and_true]
    ext <;> simp
  div₂₁ := by
    rw [upBend_latency]
    exact (dvd_trans (by decide : Nat.lcm 60 Kit.period ∣ Kit.period) ⟨14 + (m + 1), by (simp only [consts]; ring)⟩ :
      Nat.lcm 60 Kit.period ∣ 840 + 60 * (m + 1))
  div₁M := (by decide : Nat.lcm 60 Kit.period ∣ 4 * Kit.ships)
  div₂M := (by decide : Nat.lcm 60 Kit.period ∣ 4 * Kit.ships)
  div₁₂ := by
    rw [LGate.translate_latency, downBend_latency]
    exact (dvd_trans (by decide : Nat.lcm 60 Kit.period ∣ Kit.period) ⟨14 + m, by (simp only [consts]; ring)⟩ :
      Nat.lcm 60 Kit.period ∣ 840 + 60 * m)
  sep_bodies := by simp only [layout]; layout_close
  sep_proc₁ := by simp only [layout]; layout_close
  sep_proc₂ := by simp only [layout]; layout_close
  sep_w₁ j := by rw [fin1_eq j 0]; simp only [layout]; layout_close
  sep_w₂ j := by rw [fin1_eq j 0]; simp only [layout]; layout_close

/-- **Jog**: a lane that rises by `192 + 30m - 2a` rows and comes back down.
    Same row in and out; it trails a straight lane by `1152 + 120m - 8a`. -/
def jog (m a : ℕ) (hm : 1 ≤ m) (ha : 3 ≤ a) (ha' : a ≤ 14) : LGate 1 1 :=
  (upBend (m + 1) a (by omega) ha').seq _ (jogSpec m a hm ha ha')

lemma jog_inp (m a hm ha ha') : (jog m a hm ha ha').inp 0 = ⟨.east, (71, 0), 0⟩ := enTile_shape.1

lemma jog_out (m a hm ha ha') :
    (jog m a hm ha ha').out 0 = ⟨.east, (71, 324 + 4 * (a : ℤ)), 0⟩ := by
  rw [jog, LGate.seq_out, LGate.translate_out, downBend_out]
  simp only [Port.translate, jogShift, Port.mk.injEq, true_and, and_true]
  have : ((15 - a : ℕ) : ℤ) = 15 - a := by omega
  ext <;> simp [this] <;> ring

lemma jog_latency (m a hm ha ha') : (jog m a hm ha ha').latency = 1800 + 120 * m := by
  rw [jog, LGate.seq_latency, upBend_latency, LGate.translate_latency, downBend_latency]
  show 840 + 60 * (m + 1) + 4 * Kit.ships + (840 + 60 * m) = _; (simp only [consts]; ring)
