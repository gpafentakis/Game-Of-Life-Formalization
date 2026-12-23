import GameOfLifeFormalization.Hardware.Factory
import GameOfLifeFormalization.Hardware.Probe
import GameOfLifeFormalization.Hardware.RegisterZone
import GameOfLifeFormalization.Logic.TickMachine
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.BourbakiWitt

/-!
# The core of a register zone

One register in its own frame (block position 0 at the origin, gliders south-east): 13 glider
factories (`Factory.cert`) at stages `σ₀ - D·k` (one to three less, by variant) on lanes `fLane k`,
fired together, factory 0 most downstream (without the gated ship the clock ships annihilate,
`Factory.cert_idle`); the register train (`Register.cfgAt`); and the probe (`Probe.probe`) crossing
position 0. Inputs: ship `j` of factory `k` at index `13 j + k`, the probe at 39; the clock ships
(`j = 1, 2`) come every tick. Output: the probe after `M` periods, if it survived. An operation
fires the factories of its gliders (`opF`), so train order is factory order along the track. All
geometry is linear in `Geo`; the cells are the certificates and the register table.
-/

open LifeSet Device Register RegisterTable TickMachine

namespace ZoneCore

instance : DecidableEq table.Shape := inferInstanceAs (DecidableEq State)

/-- The block. -/
def blk : table.Shape := ⟨(0, 0, 0), by decide⟩
/-- The loaf: a broken register. -/
def loaf : table.Shape := ⟨(1, 0, 0), by decide⟩

/-- The lanes of the three operations, in the order they hit the block. -/
def incL : List ℤ := [-5, -5, -7, 0, 3, -5, 12]
def decL : List ℤ := [-5, 5]
def repL : List ℤ := [2, -5, -7, 5, 5, 12, -5]

lemma run_inc : table.run blk 0 incL = some (blk, 1) := rfl
lemma run_dec : table.run blk 1 decL = some (blk, 0) := rfl

lemma ge_ops : table.RunGe 0 blk 0 incL ∧ table.RunGe 0 blk 1 decL ∧ table.RunGe 0 loaf 0 repL := by
  refine ⟨?_, ?_, ?_⟩ <;>
    repeat (first | (refine ⟨by decide, _, _, rfl, ?_⟩) | (show (0 : ℤ) ≤ _; decide))

/-- The lane of each factory. -/
def fLane : Fin 13 → ℤ := ![-5, 2, -5, 5, -7, 0, 5, 3, 5, -5, 12, 12, -5]


lemma fLane_bounds (k : Fin 13) : -7 ≤ fLane k ∧ fLane k ≤ 12 := by fin_cases k <;> simp [fLane]

/-- The kind of factory `k`: even lanes use kind `true` (`Factory`). With the stages
    of `σf` this puts every gated ship in the probe's position class (`I = (0,0)`), so one bus feeds all of them. -/
def fKind (k : Fin 13) : Bool := decide (fLane k % 2 = 0)

/-- Whether factory `k` is early: lanes `1, 2 mod 4`, so that every ship arrives at the time the
    bus's skewers can reach (`Factory`). -/
def fEarly (k : Fin 13) : Bool := decide (fLane k % 4 = 1 ∨ fLane k % 4 = 2)

/-- The variant of factory `k`. -/
def fVar (k : Fin 13) : Factory.Var := (fKind k, fEarly k)

/-- The factories an operation fires, downstream first. -/
def opF : Cmd → List (Fin 13)
  | .inc => [0, 2, 4, 5, 7, 9, 11]
  | .dec => [0, 3]
  | .repair => [1, 2, 4, 6, 8, 10, 12]
  | _ => []

lemma opF_inc : (opF .inc).map fLane = incL := by decide
lemma opF_dec : (opF .dec).map fLane = decL := by decide
lemma opF_rep : (opF .repair).map fLane = repL := by decide

/-- The geometry of a zone: stage of factory 0, spacing, and the length of a
    tick in ship periods. -/
structure Geo where
  σ₀ : ℤ
  D : ℕ
  M : ℕ
  hσ : σ₀ ≤ -200
  hD : 180 ≤ D
  hM : Kit.ships ∣ M
  hC : 12 * (D : ℤ) + 100 - σ₀ ≤ M

variable (G : Geo)

namespace Geo

/-- The stage of factory `k`: the kinds need stages of opposite parity and an early factory
    is one stage further (`Factory.shift`), so that every ship is in its bus's class. -/
def σf (k : Fin 13) : ℤ := G.σ₀ - G.D * (k : ℕ) - Factory.shift (fVar k)
/-- Below the stage of the most upstream factory. -/
def σL : ℤ := G.σ₀ - 12 * G.D - 2
/-- Where factory `k` is placed. -/
def off (k : Fin 13) : ℤ × ℤ := Factory.offset (fVar k) (fLane k) (G.σf k)
/-- The tick. -/
def T : ℕ := 4 * G.M

lemma σf_le (k : Fin 13) : G.σL ≤ G.σf k ∧ G.σf k ≤ G.σ₀ := by
  have := k.isLt
  have := Factory.shift_bounds (fVar k)
  unfold σf σL
  constructor <;> nlinarith [G.hD]

lemma σf_lt {j k : Fin 13} (h : j < k) : G.σf k + G.D ≤ G.σf j + 2 := by
  unfold σf
  have := Factory.shift_bounds (fVar j); have := Factory.shift_bounds (fVar k)
  have : (j : ℕ) + 1 ≤ k := h
  have : ((j : ℕ) : ℤ) + 1 ≤ ((k : ℕ) : ℤ) := by exact_mod_cast this
  nlinarith

/-- Gliders emitted in the tick starting at `τ`, by their stage at time 0. -/
def newG (c : Cmd) (τ : ℕ) : List (ℤ × ℤ) :=
  (opF c).map fun k => (fLane k, G.σf k - ((τ + 160) / 4 : ℕ))

end Geo

/-- A register state: the shape and position at the last reset, every
    glider emitted since (stage at time 0), and the time since the reset. -/
structure St where
  s : table.Shape
  n : ℤ
  gs : List (ℤ × ℤ)
  τ : ℕ

/-- The abstract register once every glider has reacted. -/
def St.fin (st : St) : Option (table.Shape × ℤ) := table.run st.s st.n (st.gs.map Prod.fst)

/-- The conditions under which the train runs and stays clear of the factories. -/
structure Train (st : St) : Prop where
  sp : table.Spaced st.gs
  head : ∀ x ∈ st.gs, x.2 ≤ 3 * st.n + table.start
  dvd : 4 ∣ st.τ
  emit : ∀ x ∈ st.gs, G.σL ≤ x.2 + (st.τ / 4 : ℕ)
  ge : table.RunGe 0 st.s st.n (st.gs.map Prod.fst)

/-- A state between ticks: every glider was emitted at least one tick ago,
    and the register holds a block or the loaf at 0. -/
structure Valid (st : St) : Prop extends Train G st where
  old : ∀ x ∈ st.gs, G.σL + ((G.M : ℤ) - 40) ≤ x.2 + (st.τ / 4 : ℕ)
  good : (∃ v, st.fin = some (blk, v)) ∨ st.fin = some (loaf, 0)

/-- The abstract register of a state. -/
def St.reg (st : St) : AReg := match st.fin with
  | some (s, v) => ⟨v.toNat, decide (s = loaf)⟩
  | none => ⟨0, false⟩

/-- The commands a register in state `r` accepts. -/
def Legal (r : AReg) : Cmd → Prop
  | .idle => True
  | .inc => r.broken = false
  | .dec => r.broken = false ∧ r.val ≠ 0
  | .probe => r.broken = false
  | .repair => r.broken = true

lemma tb_Lmax : table.Lmax = 12 := rfl
lemma tb_gap : table.gap = 43 := rfl
lemma tb_start : table.start = -18 := rfl
lemma tb_q : table.q = 26 := rfl
lemma tb_K : table.K = 1 := rfl
lemma tb_lo : table.lo = -47 := rfl
lemma tb_rlo : table.rlo = -20 := rfl
lemma tb_gW : table.gW = 5 := rfl
lemma tb_llo : table.llo = -35 := rfl
lemma tb_lhi : table.lhi = 30 := rfl


/-- The lanes an operation sends. -/
def opL (c : Cmd) : List ℤ := (opF c).map fLane

/-- An operation that emits gliders. -/
def Emits (c : Cmd) : Prop := c = .inc ∨ c = .dec ∨ c = .repair

lemma fin_shape {st : St} (hv : Valid G st) :
    ∃ s v, st.fin = some (s, v) ∧ 0 ≤ v ∧ (s = blk ∨ (s = loaf ∧ v = 0)) := by
  obtain ⟨s', n', h₁, h₂⟩ := Table.RunGe.final table hv.ge
  rcases hv.good with ⟨v, hv'⟩ | hv'
  · refine ⟨blk, v, hv', ?_, Or.inl rfl⟩
    unfold St.fin at hv'; rw [h₁] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq] at hv'; omega
  · exact ⟨loaf, 0, hv', le_rfl, Or.inr ⟨rfl, rfl⟩⟩

lemma reg_of_fin {st : St} {s : table.Shape} {v : ℤ} (h : st.fin = some (s, v)) :
    st.reg = ⟨v.toNat, decide (s = loaf)⟩ := by
  simp [St.reg, h]

/-- **One operation on the abstract register.** A legal operation that emits gliders runs, stays at
    positions `≥ 0`, ends in a block, and does to the value what `AReg.act` says. -/
lemma run_op {s : table.Shape} {v : ℤ} (h0 : 0 ≤ v) (hs : s = blk ∨ (s = loaf ∧ v = 0))
    {c : Cmd} (hc : Emits c) (hl : Legal ⟨v.toNat, decide (s = loaf)⟩ c) :
    ∃ v', table.run s v (opL c) = some (blk, v') ∧ table.RunGe 0 s v (opL c) ∧ 0 ≤ v' ∧
      AReg.act c ⟨v.toNat, decide (s = loaf)⟩ = ⟨v'.toNat, decide (blk = loaf)⟩ := by
  have hbl : decide (blk = loaf) = false := by decide
  rcases hc with rfl | rfl | rfl
  · obtain rfl : s = blk := hs.resolve_right (by rintro ⟨rfl, -⟩; simp [Legal] at hl)
    refine ⟨1 + v, ?_, ?_, by omega, ?_⟩
    · rw [opL, opF_inc, ← zero_add v, table.run_shift, run_inc]; simp
    · rw [opL, opF_inc]
      have := table.runGe_shift 0 blk 0 v incL ge_ops.1
      simp only [zero_add] at this
      exact table.runGe_mono h0 this
    · simp only [AReg.act, hbl, AReg.mk.injEq, and_true]; omega
  · obtain rfl : s = blk := hs.resolve_right (by rintro ⟨rfl, -⟩; simp [Legal] at hl)
    have hv1 : 1 ≤ v := by simp [Legal] at hl; omega
    refine ⟨v - 1, ?_, ?_, by omega, ?_⟩
    · rw [opL, opF_dec, show v = 1 + (v - 1) by ring, table.run_shift, run_dec]; simp
    · rw [opL, opF_dec]
      have := table.runGe_shift 0 blk 1 (v - 1) decL ge_ops.2.1
      rw [show 1 + (v - 1) = v by ring] at this
      exact table.runGe_mono (by omega) this
    · simp only [AReg.act, hbl, AReg.mk.injEq, and_true]; omega
  · obtain ⟨rfl, rfl⟩ := hs.resolve_left (by rintro rfl; simp [Legal, show blk ≠ loaf by decide] at hl)
    refine ⟨0, ?_, ?_, le_rfl, ?_⟩
    · rw [opL, opF_rep]; rfl
    · rw [opL, opF_rep]; exact ge_ops.2.2
    · simp [AReg.act, hbl]

/-- After `t` generations of a tick in which `c` fired its factories. -/
def emitSt (st : St) (c : Cmd) (t : ℕ) : St := ⟨st.s, st.n, st.gs ++ G.newG c st.τ, st.τ + t⟩

/-- After `t` quiet generations. -/
def waitSt (st : St) (t : ℕ) : St := ⟨st.s, st.n, st.gs, st.τ + t⟩

/-- A probe broke the block at 0. -/
def brokenSt : St := ⟨loaf, 0, [], 0⟩

lemma newG_fst (c : Cmd) (τ : ℕ) : (G.newG c τ).map Prod.fst = opL c := by
  simp only [Geo.newG, List.map_map, opL]; rfl

lemma mem_newG {c : Cmd} {τ : ℕ} {x : ℤ × ℤ} :
    x ∈ G.newG c τ ↔ ∃ k ∈ opF c, x = (fLane k, G.σf k - ((τ + 160) / 4 : ℕ)) := by
  simp only [Geo.newG, List.mem_map, eq_comm]

lemma newG_pairwise (c : Cmd) (τ : ℕ) : (G.newG c τ).Pairwise fun a b => b.2 + table.gap ≤ a.2 := by
  unfold Geo.newG
  rw [List.pairwise_map]
  refine (show (opF c).Pairwise (· < ·) by cases c <;> decide).imp fun {a b} hab => ?_
  have := G.σf_lt hab
  have := G.hD
  rw [tb_gap]; simp only; omega

lemma div_add_160 {τ : ℕ} (h : 4 ∣ τ) : ((τ + 160) / 4 : ℕ) = τ / 4 + 40 := by omega

/-- During an emitting tick, after the factories fired, the train runs. -/
theorem train_emit {st : St} (hv : Valid G st) {c : Cmd} (hc : Emits c) (hl : Legal st.reg c)
    (t : ℕ) (ht : 160 ≤ t) (ht4 : 4 ∣ t) : Train G (emitSt G st c t) := by
  obtain ⟨s, v, hf, h0, hs⟩ := fin_shape G hv
  rw [reg_of_fin hf] at hl
  obtain ⟨v', hr, hge, -, -⟩ := run_op h0 hs hc hl
  have hd := hv.dvd
  have hn := Table.RunGe.le table hv.ge
  have hτ := div_add_160 hd
  have hM := G.hC; have hσ := G.hσ; have hD := G.hD
  refine ⟨⟨?_, ?_⟩, ?_, dvd_add hd ht4, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hv.sp.1 x hx
    · obtain ⟨k, -, rfl⟩ := (mem_newG G).mp hx
      rw [tb_Lmax]; fin_cases k <;> simp [fLane]
  · show List.Pairwise _ (st.gs ++ G.newG c st.τ)
    rw [List.pairwise_append]
    refine ⟨hv.sp.2, newG_pairwise G c st.τ, fun a ha b hb => ?_⟩
    obtain ⟨k, -, rfl⟩ := (mem_newG G).mp hb
    have h₁ := hv.old a ha
    have h₂ := (G.σf_le k)
    unfold Geo.σL at h₁ h₂
    rw [tb_gap]; simp only; push_cast at *; omega
  · simp only [emitSt]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hv.head x hx
    · obtain ⟨k, -, rfl⟩ := (mem_newG G).mp hx
      have := (G.σf_le k).2
      rw [tb_start]; simp only; push_cast at *; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := hv.emit x hx; simp only [emitSt]; omega
    · obtain ⟨k, -, rfl⟩ := (mem_newG G).mp hx
      have := (G.σf_le k).1
      simp only [emitSt]; push_cast at *; omega
  · simp only [emitSt, List.map_append, newG_fst]
    unfold St.fin at hf
    exact Table.RunGe.append table hv.ge hf hge

/-- **An emitting tick.** The state after it is valid, and the register did
    what the tick machine says. -/
theorem valid_emit {st : St} (hv : Valid G st) {c : Cmd} (hc : Emits c) (hl : Legal st.reg c) :
    Valid G (emitSt G st c G.T) ∧ (emitSt G st c G.T).reg = st.reg.act c := by
  obtain ⟨s, v, hf, h0, hs⟩ := fin_shape G hv
  rw [reg_of_fin hf] at hl ⊢
  obtain ⟨v', hr, -, hv0, hact⟩ := run_op h0 hs hc hl
  have hfin : (emitSt G st c G.T).fin = some (blk, v') := by
    unfold St.fin at hf ⊢
    simp only [emitSt, List.map_append, newG_fst, table.run_append, hf, Option.bind_some, hr]
  have htr := train_emit G hv hc (hl := by rw [reg_of_fin hf]; exact hl) G.T
    (by unfold Geo.T; have := G.hC; have := G.hσ; omega) (by unfold Geo.T; exact dvd_mul_right 4 _)
  refine ⟨{ htr with old := ?_, good := Or.inl ⟨v', hfin⟩ }, by rw [reg_of_fin hfin, hact]⟩
  intro x hx
  have hd := hv.dvd
  have hτ := div_add_160 hd
  rcases List.mem_append.mp hx with hx | hx
  · have := hv.old x hx; simp only [emitSt, Geo.T]; omega
  · obtain ⟨k, -, rfl⟩ := (mem_newG G).mp hx
    have := (G.σf_le k).1
    simp only [emitSt, Geo.T]; push_cast at *; omega

/-- A quiet tick keeps a state valid. -/
theorem valid_wait {st : St} (hv : Valid G st) {t : ℕ} (ht : 4 ∣ t) : Valid G (waitSt st t) where
  __ := hv
  dvd := dvd_add hv.dvd ht
  emit x hx := by have := hv.emit x hx; simp only [waitSt]; omega
  old x hx := by have := hv.old x hx; simp only [waitSt]; omega

lemma reg_wait (st : St) (t : ℕ) : (waitSt st t).reg = st.reg := rfl

theorem valid_broken : Valid G brokenSt where
  sp := ⟨by simp [brokenSt], by simp [brokenSt]⟩
  head := by simp [brokenSt]
  dvd := dvd_zero 4
  emit := by simp [brokenSt]
  ge := le_rfl
  old := by simp [brokenSt]
  good := Or.inr rfl


namespace Geo

/-- Ship `j` (gated, clock, cleaner) of factory `k`. -/
def pF (j : Fin 3) (k : Fin 13) : Port := (Factory.ports (fVar k) j).translate (G.off k)

/-- The box of factory `k`. -/
def fbox (k : Fin 13) : Set (ℤ × ℤ) := {p | InBox ((Factory.box (fVar k)).translate (G.off k)) p}

/-- Where the register train lives: a diagonal band, and everything at or after the reactions. -/
def strip : Set (ℤ × ℤ) :=
  {p | 2 * G.σL - 14 ≤ dg p ∧ -35 ≤ lane p ∧ lane p ≤ 30 ∧
    ((-14 ≤ lane p ∧ lane p ≤ 13) ∨ table.lo ≤ dg p)}

/-- Downstream of every factory. -/
def down : Set (ℤ × ℤ) := {p | 2 * G.σ₀ + 200 ≤ dg p}

/-- Where the probe works. -/
def pbox : Set (ℤ × ℤ) := {p | -6 ≤ p.1 ∧ p.1 ≤ 3 ∧ -32 ≤ p.2 ∧ p.2 ≤ 2 * (G.M : ℤ) + 4}

end Geo

lemma mem_fbox {k : Fin 13} {p : ℤ × ℤ} (hp : p ∈ G.fbox k) :
    G.σf k - 84 ≤ p.1 ∧ p.1 ≤ G.σf k + 83 ∧ G.σf k + fLane k - 79 ≤ p.2 ∧
      p.2 ≤ G.σf k + fLane k + 85 := by
  have := Factory.box_rel (fVar k)
  simp only [Geo.fbox, Set.mem_setOf_eq, InBox, BoundingBox.translate, Geo.off,
    Factory.offset] at hp
  omega

lemma fbox_far {j k : Fin 13} (h : j ≠ k) : FarSets (G.fbox j) (G.fbox k) := by
  intro p hp q hq
  have hp' := mem_fbox G hp
  have hq' := mem_fbox G hq
  rcases lt_or_gt_of_ne h with h | h <;> (have := G.σf_lt h; have := G.hD; unfold Far; omega)

lemma fbox_down_far (k : Fin 13) : FarSets (G.fbox k) G.down := by
  intro p hp q hq
  have h₁ := mem_fbox G hp
  have h₂ := (G.σf_le k).2
  have h₃ := fLane_bounds k
  simp only [Geo.down, Set.mem_setOf_eq, dg] at hq
  unfold Far; omega

lemma lo_le : table.lo ≤ 2 * table.start + table.Lmax + table.gW + 6 := by
  rw [tb_lo, tb_start, tb_Lmax, tb_gW]; norm_num

/-- The train stays in its strip. -/
lemma cfg_strip {st : St} (htr : Train G st) {t : ℕ} (ht : st.τ ≤ t) :
    table.cfgAt st.s st.n st.gs t ⊆ G.strip := by
  intro p hp
  have hσ := G.hσ; have hD := G.hD
  rcases table.cfgAt_sub 0 lo_le st.gs st.s st.n htr.ge t p hp with ⟨x, hx, hpx⟩ | h
  · have h₁ := (table.dg_gl hpx).1
    have h₂ := table.lane_gl hpx
    have h₃ := abs_le.mp (htr.sp.1 x hx)
    have h₄ := htr.emit x hx
    have : (st.τ / 4 : ℕ) ≤ (t / 4 : ℕ) := Nat.div_le_div_right ht
    rw [tb_Lmax] at h₃
    refine ⟨?_, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    push_cast at *; unfold Geo.σL at *; omega
  · rw [tb_lo, tb_llo, tb_lhi] at h
    refine ⟨?_, by omega, by omega, Or.inr (by rw [tb_lo]; omega)⟩
    unfold Geo.σL; nlinarith

/-- Between ticks the train is downstream of every factory. -/
lemma cfg_down {st : St} (hv : Valid G st) {t : ℕ} (ht : st.τ ≤ t) :
    table.cfgAt st.s st.n st.gs t ⊆ G.down := by
  intro p hp
  have hσ := G.hσ; have hD := G.hD; have hC := G.hC
  simp only [Geo.down, Set.mem_setOf_eq]
  rcases table.cfgAt_sub 0 lo_le st.gs st.s st.n hv.ge t p hp with ⟨x, hx, hpx⟩ | h
  · have h₁ := (table.dg_gl hpx).1
    have h₃ := abs_le.mp (hv.sp.1 x hx)
    have h₄ := hv.old x hx
    have : (st.τ / 4 : ℕ) ≤ (t / 4 : ℕ) := Nat.div_le_div_right ht
    rw [tb_Lmax] at h₃
    push_cast at *; unfold Geo.σL at *; omega
  · rw [tb_lo] at h; omega

/-- **Quiet run.** Without commands the train runs. -/
theorem quiet_run {st : St} (htr : Train G st) (k : ℕ) :
    stepSet^[k] (table.cfgAt st.s st.n st.gs st.τ : Set (ℤ × ℤ)) =
      table.cfgAt st.s st.n st.gs (st.τ + k) :=
  table.cfgAt_shift htr.sp (Table.RunGe.defined table st.gs htr.ge) htr.head _ _

namespace Geo

/-- The inputs: ship `j` of factory `k` at index `13 j + k`, the probe at 39. -/
def inp : Fin 40 → Port := fun i =>
  if h : (i : ℕ) < 39 then G.pF ⟨i / 13, by omega⟩ ⟨i % 13, by omega⟩ else Probe.probe

/-- The output: the probe after the tick. -/
def out : Fin 1 → Port := fun _ => Probe.probe.advance G.M

end Geo

/-- The input bits of a command: the gated ship of a factory if it fires,
    its clock ships always, and the probe. -/
def enc (c : Cmd) : Fin 40 → Bool := fun i =>
  if h : (i : ℕ) < 39 then
    decide ((⟨i / 13, by omega⟩ : Fin 3) ≠ 0 ∨ (⟨i % 13, by omega⟩ : Fin 13) ∈ opF c)
  else decide (c = .probe)

/-- The index of ship `j` of factory `k`. -/
def idx (j : Fin 3) (k : Fin 13) : Fin 40 := ⟨13 * j + k, by omega⟩

lemma inp_F (j : Fin 3) (k : Fin 13) : G.inp (idx j k) = G.pF j k := by
  have h₁ : (⟨(13 * (j : ℕ) + k) / 13, by omega⟩ : Fin 3) = j := Fin.ext (by simp only; omega)
  have h₂ : (⟨(13 * (j : ℕ) + k) % 13, by omega⟩ : Fin 13) = k := Fin.ext (by simp only; omega)
  simp only [Geo.inp, idx, show 13 * (j : ℕ) + k < 39 by omega, dite_true, h₁, h₂]

lemma inp_P : G.inp ⟨39, by omega⟩ = Probe.probe := rfl

/-- Ships are stated as translated cells: a goal `p ∈ (port.translate d).ship`
    makes the elaborator compute Life steps. -/
lemma inpF_ship (j : Fin 3) (k : Fin 13) :
    (G.inp (idx j k)).ship = tr (Factory.ports (fVar k) j).ship (G.off k) :=
  (congrArg Port.ship (inp_F G j k)).trans (Port.ship_translate _ _)

lemma enc_F (c : Cmd) (j : Fin 3) (k : Fin 13) : enc c (idx j k) = decide (j ≠ 0 ∨ k ∈ opF c) := by
  have h₁ : (⟨(13 * (j : ℕ) + k) / 13, by omega⟩ : Fin 3) = j := Fin.ext (by simp only; omega)
  have h₂ : (⟨(13 * (j : ℕ) + k) % 13, by omega⟩ : Fin 13) = k := Fin.ext (by simp only; omega)
  simp only [enc, idx, show 13 * (j : ℕ) + k < 39 by omega, dite_true, h₁, h₂]

lemma enc_P (c : Cmd) : enc c ⟨39, by omega⟩ = decide (c = .probe) := rfl

/-- Every input index is a factory ship or the probe. -/
lemma fin40_cases (i : Fin 40) : (∃ j k, i = idx j k) ∨ i = ⟨39, by omega⟩ := by
  obtain ⟨i, hi⟩ := i
  by_cases h : i < 39
  · exact Or.inl ⟨⟨i / 13, by omega⟩, ⟨i % 13, by omega⟩, Fin.ext (by simp only [idx]; omega)⟩
  · exact Or.inr (Fin.ext (by simp only; omega))

/-- Factory `k` at the start of a tick of command `c`: all three ships if it
    fires, the two clock ships if not. -/
def fac (c : Cmd) (k : Fin 13) : GameState :=
  tr (if k ∈ opF c then Factory.ships (fVar k) else Factory.idle (fVar k)) (G.off k)

lemma exists_fin3 {P : Fin 3 → Prop} : (∃ j, P j) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨j, h⟩; fin_cases j <;> simp_all
  · rintro (h | h | h) <;> exact ⟨_, h⟩

lemma mem_fac {c : Cmd} {k : Fin 13} {p : ℤ × ℤ} :
    p ∈ fac G c k ↔ ∃ j : Fin 3, (j ≠ 0 ∨ k ∈ opF c) ∧
      p ∈ tr (Factory.ports (fVar k) j).ship (G.off k) := by
  rw [exists_fin3]
  unfold fac
  split_ifs with hk <;>
    simp [hk, Factory.ships, Factory.idle, tr_union, Finset.mem_union, or_assoc]

/-- The ships a command sends: every factory, and the probe. -/
lemma mem_sig_enc {c : Cmd} {p : ℤ × ℤ} :
    p ∈ sig G.inp (enc c) ↔ (∃ k, p ∈ fac G c k) ∨ (c = .probe ∧ p ∈ Probe.probe.ship) := by
  rw [sig, Finset.mem_coe, mem_signals]
  constructor
  · rintro ⟨i, hx, hp⟩
    rcases fin40_cases i with ⟨j, k, rfl⟩ | rfl
    · rewrite [enc_F] at hx; rewrite [inpF_ship] at hp
      exact Or.inl ⟨k, (mem_fac G).mpr ⟨j, of_decide_eq_true hx, hp⟩⟩
    · rewrite [enc_P] at hx; rewrite [inp_P] at hp
      exact Or.inr ⟨of_decide_eq_true hx, hp⟩
  · rintro (⟨k, hp⟩ | ⟨rfl, hp⟩)
    · obtain ⟨j, hk, hp⟩ := (mem_fac G).mp hp
      refine ⟨idx j k, ?_, ?_⟩
      · rewrite [enc_F]; exact decide_eq_true hk
      · rewrite [inpF_ship]; exact hp
    · refine ⟨⟨39, by omega⟩, ?_, by rewrite [inp_P]; exact hp⟩
      rewrite [enc_P]; exact decide_eq_true rfl

/-- Factory `k` after it fired (or not). -/
def fac' (c : Cmd) (k : Fin 13) : GameState :=
  if k ∈ opF c then tr table.glider (gpos (fLane k) (G.σf k)) else ∅

lemma mem_fac' {c : Cmd} {k : Fin 13} {p : ℤ × ℤ} :
    p ∈ fac' G c k ↔ k ∈ opF c ∧ p ∈ tr table.glider (gpos (fLane k) (G.σf k)) := by
  unfold fac'
  split_ifs with hk <;> simp [hk]

lemma fac_run (c : Cmd) (k : Fin 13) : step^[160] (fac G c k) = fac' G c k := by
  unfold fac fac'
  split_ifs
  · rw [iterate_tr, (Factory.cert _).2, tr_tr]; exact congrArg _ (Factory.offset_corner _ _ _)
  · rw [iterate_tr, (Factory.cert_idle _).2]; exact Finset.image_empty _

lemma fac_in (c : Cmd) (k : Fin 13) (i : ℕ) (hi : i ≤ 160) :
    (step^[i] (fac G c k) : Set (ℤ × ℤ)) ⊆ G.fbox k := by
  have hst : StaysIn (if k ∈ opF c then Factory.ships (fVar k) else Factory.idle (fVar k))
      [Factory.box (fVar k)] 160 := by
    split_ifs
    exacts [(Factory.cert _).1, (Factory.cert_idle _).1]
  intro p hp
  rw [Finset.mem_coe, fac, iterate_tr] at hp
  obtain ⟨q, hq, rfl⟩ := mem_tr.mp hp
  obtain ⟨b, hb, hqb⟩ := hst i hi q hq
  simp only [List.mem_singleton] at hb; subst hb
  exact LGate.inBox_translate hqb _

lemma cells_blk : table.cells blk = SL.block := by
  simp [table, cellsR, pat, parts, Still.cells, blk, tr_zero]

lemma cells_loaf : table.cells loaf = SL.loaf := by
  simp [table, cellsR, pat, parts, Still.cells, loaf, tr_zero]

lemma still_loaf : step SL.loaf = SL.loaf := cells_loaf ▸ table.still loaf

lemma con_blk : table.con blk 0 = (SL.block : Set (ℤ × ℤ)) := by
  simp only [Table.con, bpos, mul_zero]
  rw [tr_zero, cells_blk]

lemma con_loaf : table.con loaf 0 = (SL.loaf : Set (ℤ × ℤ)) := by
  simp only [Table.con, bpos, mul_zero]
  rw [tr_zero, cells_loaf]

/-- The value of the register as a state. -/
lemma fin_of_reg {st : St} (hv : Valid G st) (hb : st.reg.broken = false) :
    st.fin = some (blk, (st.reg.val : ℤ)) := by
  obtain ⟨s, v, hf, h0, hs⟩ := fin_shape G hv
  rw [reg_of_fin hf] at hb ⊢
  rcases hs with rfl | ⟨rfl, rfl⟩
  · simp only; rw [Int.toNat_of_nonneg h0]; exact hf
  · simp at hb

lemma probe_hT {st : St} (_hv : Valid G st) (t : ℕ) :
    3 * (table.K : ℤ) + 3 * 7 ≤ ((st.τ + t) / 4 : ℕ) +
      (G.σL + ((G.M : ℤ) - 40) - (st.τ / 4 : ℕ)) - table.start - table.q := by
  have : (st.τ / 4 : ℕ) ≤ ((st.τ + t) / 4 : ℕ) := Nat.div_le_div_right (by omega)
  have hC := G.hC
  rw [tb_K, tb_start, tb_q]; unfold Geo.σL; push_cast at *; omega

/-- After its reactions the train is its still life at the final position, or below row 3. -/
lemma con_or_low {st : St} (hv : Valid G st) {s : table.Shape} {v : ℤ} (hf : st.fin = some (s, v))
    (t : ℕ) : table.cfgAt st.s st.n st.gs (st.τ + t) = table.con s v ∨
      ∀ p ∈ table.cfgAt st.s st.n st.gs (st.τ + t), 3 ≤ p.1 := by
  refine (table.probe_clear st.gs st.s st.n s v hf _ (fun x hx => by have := hv.old x hx; omega)
    hv.sp hv.head 7 (st.τ + t) (probe_hT G hv t)).imp_right fun h p hp => ?_
  have := h p hp
  have : (st.τ / 4 : ℕ) ≤ ((st.τ + t) / 4 : ℕ) := Nat.div_le_div_right (by omega)
  have hC := G.hC
  rw [tb_rlo] at *; unfold Geo.σL at *
  push_cast at *
  omega

/-- The block's cells, at position 0. -/
lemma block_cells_box : ∀ p ∈ SL.block, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by decide

/-- **Not zero.** The train stays below row 3, where the probe cannot reach. -/
lemma rows_ge {st : St} (hv : Valid G st) (hb : st.reg.broken = false) (hz : st.reg.val ≠ 0)
    (t : ℕ) : ∀ p ∈ table.cfgAt st.s st.n st.gs (st.τ + t), 3 ≤ p.1 := by
  refine (con_or_low G hv (fin_of_reg G hv hb) t).elim (fun h p hp => ?_) id
  rw [h] at hp
  obtain ⟨r, hr, rfl⟩ := mem_tr.mp hp
  have := (block_cells_box r hr).1
  simp only [bpos, Prod.fst_add]
  omega

/-- **Zero.** The train has settled into block 0. -/
lemma settled_zero {st : St} (hv : Valid G st) (hb : st.reg.broken = false) (hz : st.reg.val = 0)
    (t : ℕ) : table.cfgAt st.s st.n st.gs (st.τ + t) = (SL.block : Set (ℤ × ℤ)) := by
  have hf := fin_of_reg G hv hb
  simp only [hz, Nat.cast_zero] at hf
  rw [← con_blk]
  refine table.settled_of_final_le st.gs st.s st.n blk 0 hf 43 (by rw [tb_K]; norm_num)
    (hv.sp.2.imp fun h => by rw [tb_gap] at h; push_cast; exact h)
    (G.σL + ((G.M : ℤ) - 40) - (st.τ / 4 : ℕ))
    (fun x hx => by have := hv.old x hx; omega) hv.sp hv.head (st.τ + t) ?_ le_rfl
  have := probe_hT G hv t
  rw [tb_K] at *; push_cast at *; omega

/-- The box of the block and the loaf at position 0. -/
def obox : Set (ℤ × ℤ) := {p | -4 ≤ p.1 ∧ p.1 ≤ 1 ∧ -4 ≤ p.2 ∧ p.2 ≤ 1}



/-- **Where a valid register rests.** Between and after its own reactions the
    train is below row 3, or it is the block or the loaf at position 0. -/
lemma idle_rows {st : St} (hv : Valid G st) (t : ℕ) :
    ∀ p ∈ table.cfgAt st.s st.n st.gs (st.τ + t), 3 ≤ p.1 ∨ p ∈ obox := by
  obtain ⟨s, v, hf, h0, hs⟩ := fin_shape G hv
  rcases con_or_low G hv hf t with h | h
  · rw [h]
    intro p hp
    simp only [Table.con, bpos] at hp
    obtain ⟨r, hr, rfl⟩ := mem_tr.mp hp
    rcases hs with rfl | ⟨rfl, rfl⟩
    · rw [cells_blk] at hr
      have := block_cells_box r hr
      rcases eq_or_lt_of_le h0 with h0 | h0
      · subst h0; right; simp only [obox, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add]; omega
      · left; simp only [Prod.fst_add]; omega
    · rw [cells_loaf] at hr
      have := (by decide : ∀ p ∈ SL.loaf, -4 ≤ p.1 ∧ p.1 ≤ -1 ∧ -4 ≤ p.2 ∧ p.2 ≤ -1) r hr
      right; simp only [obox, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add]; omega
  · exact fun p hp => Or.inl (h p hp)

/-- Where the core rests between ticks. -/
def rest : Set (ℤ × ℤ) := G.strip ∩ {p | 3 ≤ p.1 ∨ p ∈ obox}

lemma cfg_rest {st : St} (hv : Valid G st) (t : ℕ) :
    (table.cfgAt st.s st.n st.gs (st.τ + t) : Set (ℤ × ℤ)) ⊆ rest G :=
  fun p hp => ⟨cfg_strip G hv.toTrain (by omega) hp, idle_rows G hv t p hp⟩

lemma corridor_rows (M : ℕ) {p : ℤ × ℤ} (hp : InBox (Probe.probe.corridor M) p) :
    -5 ≤ p.1 ∧ p.1 ≤ 0 ∧ -30 ≤ p.2 ∧ p.2 ≤ -19 + 2 * (M : ℤ) := by
  simp only [InBox, Probe.probe, Port.corridor, ShipBox] at hp
  omega

/-- **The probe passes** a register whose value is not zero. -/
theorem probe_pass_run {st : St} (hv : Valid G st) (hb : st.reg.broken = false)
    (hz : st.reg.val ≠ 0) (j : ℕ) (hj : j ≤ G.T) :
    stepSet^[j] ((Probe.probe.ship : Set (ℤ × ℤ)) ∪ table.cfgAt st.s st.n st.gs st.τ) =
      (step^[j] Probe.probe.ship : Set (ℤ × ℤ)) ∪ table.cfgAt st.s st.n st.gs (st.τ + j) := by
  rw [stepSet_iterate_union_far j (RA := {p | InBox (Probe.probe.corridor G.M) p})
    (RB := {p | 3 ≤ p.1}), stepSet_iterate_coe, quiet_run G hv.toTrain]
  · intro i hi p hp
    rw [stepSet_iterate_coe] at hp
    obtain ⟨b, hb', hpb⟩ := Port.ship_staysIn Probe.probe G.M i (by unfold Geo.T at hj; omega) p hp
    simp only [List.mem_singleton] at hb'; subst hb'; exact hpb
  · intro i _
    rw [quiet_run G hv.toTrain]
    exact fun p hp => rows_ge G hv hb hz i p hp
  · intro p hp q hq
    have h₁ := corridor_rows G.M hp
    simp only [Set.mem_setOf_eq] at hq; unfold Far; omega

lemma hit_in (i : ℕ) : (step^[i] (Probe.probe.ship ∪ SL.block) : Set (ℤ × ℤ)) ⊆ G.pbox := by
  intro p hp
  have hbox : ∀ q, InBox Probe.box q → q ∈ G.pbox := fun q hq => by
    have := G.hC; have := G.hσ
    simp only [InBox, Probe.box] at hq
    simp only [Geo.pbox, Set.mem_setOf_eq]; omega
  by_cases hi : i ≤ 60
  · obtain ⟨b, hb', hpb⟩ := Probe.probe_cert.1 i hi p hp
    simp only [List.mem_singleton] at hb'; subst hb'; exact hbox p hpb
  · rw [Finset.mem_coe, show i = (i - 60) + 60 by omega, Function.iterate_add_apply,
      Probe.probe_hit, Function.iterate_fixed still_loaf] at hp
    have h60 := Probe.probe_cert.1 60 le_rfl p (by rw [Probe.probe_hit]; exact hp)
    obtain ⟨b, hb', hpb⟩ := h60
    simp only [List.mem_singleton] at hb'; subst hb'; exact hbox p hpb

/-- **The probe hits** a register whose value is zero and breaks it. -/
theorem probe_hit_run {st : St} (hv : Valid G st) (hb : st.reg.broken = false)
    (hz : st.reg.val = 0) (j : ℕ) :
    stepSet^[j] ((Probe.probe.ship : Set (ℤ × ℤ)) ∪ table.cfgAt st.s st.n st.gs st.τ) =
      (step^[j] (Probe.probe.ship ∪ SL.block) : Set (ℤ × ℤ)) := by
  have := settled_zero G hv hb hz 0
  rw [add_zero] at this
  rw [this, ← Finset.coe_union, stepSet_iterate_coe]

lemma probe_hit_end (j : ℕ) (hj : 60 ≤ j) : step^[j] (Probe.probe.ship ∪ SL.block) = SL.loaf := by
  rw [show j = (j - 60) + 60 by omega, Function.iterate_add_apply, Probe.probe_hit,
    Function.iterate_fixed still_loaf]

/-- Reads a command off the input bits (factories 1, 3, 5 belong to one operation each). -/
def decode (x : Fin 40 → Bool) : Cmd :=
  if x ⟨39, by omega⟩ then .probe
  else if x ⟨3, by omega⟩ then .dec
  else if x ⟨1, by omega⟩ then .repair
  else if x ⟨5, by omega⟩ then .inc
  else .idle

lemma decode_enc (c : Cmd) : decode (enc c) = c := by cases c <;> rfl

/-- The state after a tick of command `c`. -/
def next (st : St) : Cmd → St
  | .idle => waitSt st G.T
  | .probe => if st.reg.val = 0 then brokenSt else waitSt st G.T
  | .inc => emitSt G st .inc G.T
  | .dec => emitSt G st .dec G.T
  | .repair => emitSt G st .repair G.T

lemma T_dvd : 4 ∣ G.T := dvd_mul_right 4 _

/-- **A tick of the abstract register.** -/
theorem next_spec {st : St} (hv : Valid G st) {c : Cmd} (hl : Legal st.reg c) :
    Valid G (next G st c) ∧ (next G st c).reg = st.reg.act c := by
  cases c with
  | idle => exact ⟨valid_wait G hv (T_dvd G), rfl⟩
  | inc => exact valid_emit G hv (Or.inl rfl) hl
  | dec => exact valid_emit G hv (Or.inr (Or.inl rfl)) hl
  | repair => exact valid_emit G hv (Or.inr (Or.inr rfl)) hl
  | probe =>
    simp only [next]
    split_ifs with hz
    · refine ⟨valid_broken G, ?_⟩
      rw [show brokenSt.reg = ⟨0, true⟩ from rfl]; simp [AReg.act, hz]
    · refine ⟨valid_wait G hv (T_dvd G), ?_⟩
      rw [reg_wait]
      have hb : st.reg.broken = false := hl
      rcases hr : st.reg with ⟨v, b⟩
      rw [hr] at hz hb; simp only at hz hb; subst hb
      simp [AReg.act, hz]

open Classical in
/-- The cells of a state: the train if the state is valid. -/
noncomputable def body (st : St) : Set (ℤ × ℤ) :=
  if Valid G st then table.cfgAt st.s st.n st.gs st.τ else ∅

open Classical in
/-- Time passing. -/
noncomputable def idleSt (st : St) (j : ℕ) : St := if Valid G st then waitSt st j else st

lemma body_valid {st : St} (hv : Valid G st) : body G st = table.cfgAt st.s st.n st.gs st.τ := by
  simp only [body, if_pos hv]

lemma body_invalid {st : St} (hv : ¬Valid G st) : body G st = ∅ := by simp only [body, if_neg hv]

lemma out_eq : G.out = fun _ => Probe.probe.advance G.M := rfl

lemma sig_one (q : Port) (b : Bool) :
    sig (fun _ : Fin 1 => q) (fun _ => b) = if b then (q.ship : Set (ℤ × ℤ)) else ∅ := by
  ext p
  simp only [sig, Finset.mem_coe, mem_signals]
  cases b <;> simp

/-- The region the gate works in. -/
def procs : Set (ℤ × ℤ) := G.strip ∪ (⋃ k, G.fbox k) ∪ G.pbox

lemma corridor_in {p : ℤ × ℤ} (hp : InBox (Probe.probe.corridor G.M) p) : p ∈ G.pbox := by
  have := corridor_rows G.M hp
  simp only [Geo.pbox, Set.mem_setOf_eq]; omega

/-- Everything but the factories: the probe if the command sends it, and the train. -/
def pX (st : St) (c : Cmd) : Set (ℤ × ℤ) :=
  (if c = .probe then (Probe.probe.ship : Set (ℤ × ℤ)) else ∅) ∪ table.cfgAt st.s st.n st.gs st.τ

/-- Where it stays during a tick. -/
def xR : Set (ℤ × ℤ) := (G.strip ∩ G.down) ∪ G.pbox

lemma pX_ne {st : St} {c : Cmd} (hc : c ≠ .probe) : pX st c = table.cfgAt st.s st.n st.gs st.τ := by
  simp [pX, hc]

lemma pX_probe (st : St) :
    pX st .probe = (Probe.probe.ship : Set (ℤ × ℤ)) ∪ table.cfgAt st.s st.n st.gs st.τ := by
  simp [pX]

lemma fbox_pbox_far (k : Fin 13) : FarSets (G.fbox k) G.pbox := by
  intro p hp q hq
  have h₁ := mem_fbox G hp
  have h₂ := (G.σf_le k).2
  have h₃ := fLane_bounds k
  have := G.hσ
  simp only [Geo.pbox, Set.mem_setOf_eq] at hq
  unfold Far; omega

lemma fbox_xR_far (k : Fin 13) : FarSets (G.fbox k) (xR G) :=
  ((fbox_down_far G k).mono le_rfl Set.inter_subset_right).union_right (fbox_pbox_far G k)

lemma T_ge : 160 ≤ G.T := by unfold Geo.T; have := G.hC; have := G.hσ; omega

/-- The probe and the train stay in their region. -/
lemma pX_in {st : St} (hv : Valid G st) {c : Cmd} (hl : Legal st.reg c) (i : ℕ) (hi : i ≤ G.T) :
    stepSet^[i] (pX st c) ⊆ xR G := by
  have hE : ∀ t, st.τ ≤ t → (table.cfgAt st.s st.n st.gs t : Set (ℤ × ℤ)) ⊆ xR G :=
    fun t ht p hp => Or.inl ⟨cfg_strip G hv.toTrain ht hp, cfg_down G hv ht hp⟩
  by_cases hc : c = .probe
  · subst hc
    have hb : st.reg.broken = false := hl
    rw [pX_probe]
    by_cases hz : st.reg.val = 0
    · rw [probe_hit_run G hv hb hz]; exact fun p hp => Or.inr (hit_in G i hp)
    · rw [probe_pass_run G hv hb hz i hi]
      refine Set.union_subset (fun p hp => Or.inr ?_) (hE _ (by omega))
      rw [Finset.mem_coe] at hp
      obtain ⟨b, hb', hpb⟩ := Port.ship_staysIn Probe.probe G.M i (by unfold Geo.T at hi; omega) p hp
      simp only [List.mem_singleton] at hb'; subst hb'; exact corridor_in G hpb
  · rw [pX_ne hc, quiet_run G hv.toTrain]
    exact hE _ (by omega)

/-- The parts of the world during the first 160 generations of a tick. -/
def part (st : St) (c : Cmd) : Option (Fin 13) → Set (ℤ × ℤ)
  | none => pX st c
  | some k => (fac G c k : Set (ℤ × ℤ))

/-- Their regions. -/
def partR : Option (Fin 13) → Set (ℤ × ℤ)
  | none => xR G
  | some k => G.fbox k

lemma partR_far : ∀ i j, i ≠ j → FarSets (partR G i) (partR G j)
  | none, none, h => absurd rfl h
  | none, some k, _ => (fbox_xR_far G k).symm
  | some k, none, _ => fbox_xR_far G k
  | some _, some _, h => fbox_far G (fun e => h (congrArg some e))

lemma world_eq (st : St) (c : Cmd) :
    sig G.inp (enc c) ∪ table.cfgAt st.s st.n st.gs st.τ = ⋃ o, part G st c o := by
  ext p
  rw [Set.mem_union, mem_sig_enc]
  simp only [Set.mem_iUnion, Option.exists, part, pX, Finset.mem_coe, Set.mem_union]
  by_cases hc : c = .probe
  · subst hc; simp only [if_true]; generalize Probe.probe.ship = S; tauto
  · simp only [hc, if_false, false_and, Set.mem_empty_iff_false, false_or, or_false]; tauto

/-- **The first 160 generations of a tick**, part by part. -/
lemma parts_run {st : St} (hv : Valid G st) {c : Cmd} (hl : Legal st.reg c) (N : ℕ)
    (hN : N ≤ 160) :
    stepSet^[N] (sig G.inp (enc c) ∪ table.cfgAt st.s st.n st.gs st.τ) =
      ⋃ o, stepSet^[N] (part G st c o) := by
  rw [world_eq G st c]
  refine stepSet_iterate_iUnion_far N (R := partR G) (fun o i hi => ?_) (partR_far G)
  rcases o with _ | k
  · exact pX_in G hv hl i (by have := T_ge G; omega)
  · simp only [part, partR]; rw [stepSet_iterate_coe]; exact fac_in G c k i (by omega)

/-- After 160 generations: the factories' gliders, and the rest. -/
lemma world_160 {st : St} (hv : Valid G st) {c : Cmd} (hl : Legal st.reg c) :
    stepSet^[160] (sig G.inp (enc c) ∪ table.cfgAt st.s st.n st.gs st.τ) =
      (⋃ k, (fac' G c k : Set (ℤ × ℤ))) ∪ stepSet^[160] (pX st c) := by
  rw [parts_run G hv hl 160 le_rfl]
  ext p
  simp only [Set.mem_iUnion, Option.exists, part, Set.mem_union, stepSet_iterate_coe, fac_run]
  tauto


/-- **A quiet tick.** When no factory fires, the clock ships are gone after
    160 generations and only the probe and the train are left. -/
lemma quiet_tick {st : St} (hv : Valid G st) {c : Cmd} (hl : Legal st.reg c) (hc : opF c = [])
    (j : ℕ) (hj : 160 ≤ j) :
    stepSet^[j] (sig G.inp (enc c) ∪ table.cfgAt st.s st.n st.gs st.τ) = stepSet^[j] (pX st c) := by
  have h0 : (⋃ k, (fac' G c k : Set (ℤ × ℤ))) = ∅ := by simp [fac', hc]
  rw [show j = (j - 160) + 160 by omega, Function.iterate_add_apply, world_160 G hv hl, h0,
    Set.empty_union, ← Function.iterate_add_apply]

/-- After 160 generations every firing factory has made its glider; the gliders join the train. -/
theorem emit_mid {st : St} (hv : Valid G st) {c : Cmd} (hc : Emits c) (hl : Legal st.reg c) :
    stepSet^[160] (sig G.inp (enc c) ∪ table.cfgAt st.s st.n st.gs st.τ) =
      table.cfgAt st.s st.n (st.gs ++ G.newG c st.τ) (st.τ + 160) := by
  have hcp : c ≠ .probe := by rcases hc with rfl | rfl | rfl <;> decide
  have htr := train_emit G hv hc hl 160 le_rfl (by norm_num)
  have hd := hv.dvd
  have hτ := div_add_160 hd
  have hσ := G.hσ
  rw [world_160 G hv hl, pX_ne hcp, quiet_run G hv.toTrain,
    table.cfgAt_append_list 0 (G.newG c st.τ) st.gs st.s st.n (st.τ + 160) htr.ge (fun y hy => by
      obtain ⟨k, -, rfl⟩ := (mem_newG G).mp hy
      have := (G.σf_le k).2
      rw [tb_start]; simp only; push_cast at *; omega)]
  have hgl : ∀ k, (table.gl (fLane k) (G.σf k - ((st.τ + 160) / 4 : ℕ)) (st.τ + 160) : Set (ℤ × ℤ)) =
      ↑(tr table.glider (gpos (fLane k) (G.σf k))) := fun k => by
    rw [table.gl_at (dvd_add hd (by norm_num))]
  ext p
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨k, hp⟩ | hp)
    · rw [Finset.mem_coe, mem_fac'] at hp
      obtain ⟨hk, hp⟩ := hp
      refine Or.inr ((table.mem_flight).mpr ⟨_, (mem_newG G).mpr ⟨k, hk, rfl⟩, ?_⟩)
      rw [← Finset.mem_coe, hgl k]; exact hp
    · exact Or.inl hp
  · rintro (hp | hp)
    · exact Or.inr hp
    · obtain ⟨x, hx, hpx⟩ := (table.mem_flight).mp hp
      obtain ⟨k, hk, rfl⟩ := (mem_newG G).mp hx
      refine Or.inl ⟨k, ?_⟩
      rw [Finset.mem_coe, mem_fac']
      refine ⟨hk, ?_⟩
      rw [← Finset.mem_coe, ← hgl k]; exact hpx

/-- **An emitting tick**, at every generation from 160 on: the train with its new gliders. -/
theorem emit_run {st : St} (hv : Valid G st) {c : Cmd} (hc : Emits c) (hl : Legal st.reg c)
    (j : ℕ) (hj : 160 ≤ j) :
    stepSet^[j] (sig G.inp (enc c) ∪ table.cfgAt st.s st.n st.gs st.τ) =
      table.cfgAt st.s st.n (st.gs ++ G.newG c st.τ) (st.τ + j) := by
  have htr := train_emit G hv hc hl 160 le_rfl (by norm_num)
  have hq := quiet_run G htr (j - 160)
  simp only [emitSt] at hq
  rw [show j = (j - 160) + 160 by omega, Function.iterate_add_apply, emit_mid G hv hc hl, hq,
    show st.τ + 160 + (j - 160) = st.τ + (j - 160 + 160) by omega]

/-- The first 160 generations stay in the gate's region. -/
lemma early_in {st : St} (hv : Valid G st) {c : Cmd} (hl : Legal st.reg c) (j : ℕ) (hj : j ≤ 160) :
    stepSet^[j] (sig G.inp (enc c) ∪ table.cfgAt st.s st.n st.gs st.τ) ⊆ procs G := by
  rw [parts_run G hv hl j hj]
  intro p hp
  obtain ⟨o, hp⟩ := Set.mem_iUnion.mp hp
  rcases o with _ | k
  · rcases pX_in G hv hl j (by have := T_ge G; omega) hp with h | h
    exacts [Or.inl (Or.inl h.1), Or.inr h]
  · simp only [part] at hp
    rw [stepSet_iterate_coe] at hp
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, fac_in G c k j hj hp⟩))

lemma emit_in {st : St} (hv : Valid G st) {c : Cmd} (hc : Emits c) (hl : Legal st.reg c) (j : ℕ) :
    stepSet^[j] (sig G.inp (enc c) ∪ table.cfgAt st.s st.n st.gs st.τ) ⊆ procs G := by
  by_cases hj' : j ≤ 160
  · exact early_in G hv hl j hj'
  · have htr := train_emit G hv hc hl 160 le_rfl (by norm_num)
    rw [emit_run G hv hc hl j (by omega)]
    exact fun p hp => Or.inl (Or.inl (cfg_strip G htr (by simp only [emitSt]; omega) hp))

/-- **The zone core.** -/
noncomputable def core : SGate 40 1 where
  S := St
  body := body G
  inp := G.inp
  out := G.out
  T := G.T
  hT := by obtain ⟨r, hr⟩ := G.hM; exact ⟨r, by unfold Geo.T; (simp only [consts] at *; omega)⟩
  δ st x := next G st (decode x)
  o st x := fun _ => decide (decode x = .probe ∧ st.reg.val ≠ 0)
  idle := idleSt G
  tight := rest G
  procs := procs G
  ok st x := Valid G st ∧ ∃ c, x = enc c ∧ Legal st.reg c
  idle_run st k hk := by
    by_cases hv : Valid G st
    · have hv' := valid_wait G hv (dvd_trans (by norm_num) hk : 4 ∣ k)
      rw [body_valid G hv, quiet_run G hv.toTrain, idleSt, if_pos hv, body_valid G hv']
      rfl
    · rw [body_invalid G hv, idleSt, if_neg hv, body_invalid G hv]
      exact Function.iterate_fixed (by ext p; simp [stepSet_empty]) k
  idle_in st k := by
    by_cases hv : Valid G st
    · rw [body_valid G hv, quiet_run G hv.toTrain]
      exact cfg_rest G hv k
    · rw [body_invalid G hv, Function.iterate_fixed (by ext p; simp [stepSet_empty]) k]
      exact Set.empty_subset _
  run st x h := by
    obtain ⟨hv, c, rfl, hl⟩ := h
    simp only [decode_enc]
    rw [body_valid G hv]
    by_cases hc : Emits c
    · have hv' := (valid_emit G hv hc hl).1
      rw [emit_run G hv hc hl G.T (by unfold Geo.T; have := G.hC; have := G.hσ; omega)]
      rcases hc with rfl | rfl | rfl <;>
      simp only [next, reduceCtorEq, false_and, decide_false, out_eq, sig_one,
        Bool.false_eq_true, ite_false, Set.union_empty, emitSt] <;>
      exact (body_valid G hv').symm
    cases c with
    | idle =>
      have hv' := valid_wait G hv (T_dvd G)
      rw [quiet_tick G hv hl rfl G.T (T_ge G), pX_ne (c := .idle) (by decide),
        quiet_run G hv.toTrain]
      simp only [next, reduceCtorEq, false_and, decide_false, out_eq, sig_one,
        Bool.false_eq_true, ite_false, Set.union_empty, waitSt]
      exact (body_valid G hv').symm
    | inc | dec | repair => exact absurd (by simp [Emits]) hc
    | probe =>
      have hb : st.reg.broken = false := hl
      rw [quiet_tick G hv hl rfl G.T (T_ge G), pX_probe]
      by_cases hz : st.reg.val = 0
      · rw [probe_hit_run G hv hb hz, probe_hit_end _ (by unfold Geo.T; have := G.hC; have := G.hσ; omega)]
        simp only [next, hz, if_true, body_valid G (valid_broken G), ne_eq, not_true_eq_false,
          and_false, decide_false, out_eq, sig_one, Bool.false_eq_true, ite_false, Set.union_empty]
        rw [brokenSt, show table.cfgAt loaf 0 [] 0 = table.con loaf 0 from rfl, con_loaf]
      · have hv' := valid_wait G hv (T_dvd G)
        rw [probe_pass_run G hv hb hz G.T le_rfl]
        simp only [next, hz, if_false, body_valid G hv', ne_eq, not_false_eq_true, and_self,
          decide_true, out_eq, sig_one, ite_true]
        rw [Geo.T, Port.ship_travels _]
        simp only [waitSt]
        exact Set.union_comm _ _
  run_in st x h j hj := by
    obtain ⟨hv, c, rfl, hl⟩ := h
    rw [body_valid G hv]
    have hE : ∀ t, st.τ ≤ t → (table.cfgAt st.s st.n st.gs t : Set (ℤ × ℤ)) ⊆ procs G :=
      fun t ht p hp => Or.inl (Or.inl (cfg_strip G hv.toTrain ht hp))
    by_cases hj' : j ≤ 160
    · exact early_in G hv hl j hj'
    cases c with
    | idle =>
      rw [quiet_tick G hv hl rfl j (by omega), pX_ne (c := .idle) (by decide),
        quiet_run G hv.toTrain]
      exact hE _ (by omega)
    | probe =>
      rw [quiet_tick G hv hl rfl j (by omega), pX_probe]
      by_cases hz : st.reg.val = 0
      · rw [probe_hit_run G hv hl hz]
        exact fun p hp => Or.inr (hit_in G j hp)
      · rw [probe_pass_run G hv hl hz j hj]
        refine Set.union_subset (fun p hp => Or.inr ?_) (hE _ (by omega))
        rw [Finset.mem_coe] at hp
        obtain ⟨b, hb', hpb⟩ := Port.ship_staysIn Probe.probe G.M j (by unfold Geo.T at hj; omega) p hp
        simp only [List.mem_singleton] at hb'; subst hb'; exact corridor_in G hpb
    | inc | dec | repair => exact emit_in G hv (by simp [Emits]) hl j

end ZoneCore
