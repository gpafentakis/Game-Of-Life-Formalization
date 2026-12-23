import GameOfLifeFormalization.BitsFile
import GameOfLifeFormalization.Topology
import Mathlib.Algebra.CharP.Defs

/-!
# Signals: the LWSS and the kit's clock

A signal is a lightweight spaceship (`LWSSOnly`, heading east; `LWSSDir d` for the four headings).
`iterate_glide`: a pattern that moves by `d` every `p` generations moves by `n • d` every `p n`.
-/

def LWSSOnly : GameState := {(0, 0), (0, 3), (1, 4), (2, 0), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4)}

/-- A pattern that moves by `d` every `p` generations moves by `n • d` every `p n`. -/
lemma iterate_glide {s : GameState} {p : ℕ} {d : ℤ × ℤ} (h : step^[p] s = s.image (· + d)) :
    ∀ n : ℕ, step^[p * n] s = s.image (· + (n : ℤ) • d)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, Function.iterate_add_apply, h, iterate_step_translate, iterate_glide h n,
      Finset.image_image]
    congr 1; funext x; simp only [Function.comp_apply]; push_cast; rw [add_smul, one_smul]; abel

/-! ## The kit's clock

Every tile of the kit (the eater, the fork, the turn, the collisions) repeats after
`Kit.period = 60` generations, and a tile answers `Kit.latency = 300` generations after its
input arrives (five periods). An LWSS repeats every 4 generations and moves 2 cells, so a kit period is
`Kit.ships = 15` LWSS periods and `Kit.pitch = 30` cells of travel. Their values are in the
`simp` and `layout` sets, so `simp`, `norm_num` and `layout_close` see the numbers. -/
namespace Kit

/-- The period of every tile body, in generations. -/
def period : ℕ := 60
/-- LWSS periods (4 generations each) in a kit period. -/
def ships : ℕ := period / 4
/-- Cells an LWSS travels in a kit period (2 per LWSS period). -/
def pitch : ℕ := 2 * ships
/-- The latency of a tile: five periods, in generations. -/
def latency : ℕ := 5 * period

@[simp, layout, consts] lemma period_eq : period = 60 := rfl
@[simp, layout, consts] lemma ships_eq : ships = 15 := rfl
@[simp, layout, consts] lemma pitch_eq : pitch = 30 := rfl
@[simp, layout, consts] lemma latency_eq : latency = 300 := rfl

end Kit

set_option hygiene false in
/-- Close a layout goal: load the linear facts of the layout parameters `G` and of the local
    indices `z`, `a`, `b`, `i`, `j`, `c` (with `h : a < b` or `h : i < j`; each `try`, so the
    fields a layout lacks are skipped), unfold with the `layout` set (and the listed definitions)
    and the named constants with `consts`, split the conjunctions of every remaining goal and
    finish every part by `omega` (or `rfl`/`decide`).
    A disjunction is tried one disjunct at a time, so `omega` never case-splits a long one. -/
syntax "layout_close" (" [" ident,* "]")? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| layout_close) => `(tactic| layout_close [layout])
  | `(tactic| layout_close [$ls,*]) => `(tactic| (
    try have := G.hxo
    try have := G.hLg
    try have := G.hxo'
    try have := G.hLg'
    try have := G.hk
    try have := G.room
    try have := G.hcst
    try have := G.hσ
    try have := G.hσ'
    try have := G.hXs
    try have := G.hE₀
    try have := G.hE₀'
    try have := G.hR₀
    try have := G.hR₀'
    try have := z.isLt
    try have := c.isLt
    try have := a.isLt
    try have := i.isLt
    try have := b.isLt
    try have := j.isLt
    try have : (a : ℕ) < b := h
    try have : (i : ℕ) < j := h
    try have := Answer.Geo.tab b
    try have := Answer.Geo.tab z
    try have := Answer.Geo.tab a
    try simp only [layout, $[$ls:ident],*]
    try simp only [consts] at *
    all_goals (repeat' apply And.intro) <;> first
        | ((repeat (first | (refine Or.inl ?_; omega) | refine Or.inr ?_)) <;> omega)
        | omega | rfl | decide))

inductive Direction where
  | east   -- +j (canonical: the East frame is what LWSSOnly travels in)
  | north  -- -i  (90° CCW from East)
  | west   -- -j  (180°)
  | south  -- +i  (270° CCW)
  deriving DecidableEq, Repr

namespace Direction

/-- Rotation map sending East frame to direction `d`. East = id; others
    compose the basic 90° rotation. -/
def rot : Direction → (ℤ × ℤ → ℤ × ℤ)
  | .east  => id
  | .north => fun p => (-p.2, p.1)
  | .west  => fun p => (-p.1, -p.2)
  | .south => fun p => (p.2, -p.1)

/-- Per-period (4-gen) displacement of an LWSS travelling in direction `d`. -/
def delta : Direction → ℤ × ℤ
  | .east  => (0, 2)
  | .north => (-2, 0)
  | .west  => (0, -2)
  | .south => (2, 0)

end Direction

lemma iterate_step_dir (d : Direction) (s : GameState) (k : ℕ) :
    step^[k] (s.image d.rot) = (step^[k] s).image d.rot := by
  cases d
  · simp [Direction.rot]
  · exact iterate_step_rotate90 s k
  · exact iterate_step_rotate180 s k
  · exact iterate_step_rotate270 s k

def LWSSDir (d : Direction) : GameState := LWSSOnly.image d.rot

/-- The LWSS heading `d` moves by `d.delta` every four generations. -/
theorem lwss_propagates_dir (d : Direction) :
    step^[4] (LWSSDir d) = (LWSSDir d).image (· + d.delta) := by
  unfold LWSSDir
  rw [iterate_step_dir, (by decide +kernel : step^[4] LWSSOnly = LWSSOnly.image (· + (0, 2))),
    Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  rintro ⟨a, b⟩ _
  cases d <;> simp [Direction.rot, Direction.delta, add_comm]

/-- Within a period the LWSS stays in rows `[-1, 4]` and columns `[0, 7]`. -/
lemma lwss_phase_bounds :
    ∀ r < 4, ∀ p ∈ step^[r] LWSSOnly, -1 ≤ p.1 ∧ p.1 ≤ 4 ∧ 0 ≤ p.2 ∧ p.2 ≤ 7 := by decide +kernel
