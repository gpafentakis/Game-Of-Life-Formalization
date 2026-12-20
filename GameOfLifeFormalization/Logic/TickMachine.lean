import GameOfLifeFormalization.Logic.CounterMachine

/-!
# Counter machines run tick by tick

No cells here: the contract between controller and registers. Each tick a register
gets `idle`, `inc`, `dec` (positive values only), `probe` (answer "not zero" next tick; at zero the
probe breaks the register, block ↦ loaf) or `repair` (loaf ↦ block 0). The controller is a Mealy
machine on last tick's answers running `δ`: `inc` and `jump` take a tick, `dec r z p` two (`probe`,
then `dec` or `repair`). Halting states idle. `eval_iff_ticks`: `δ` halts in `y` iff at some tick
the controller is halted and the registers hold `y`.
-/

open Turing

namespace TickMachine

/-- A command to one register for one tick. -/
inductive Cmd
  | idle
  | inc
  | dec
  | probe
  | repair
  deriving DecidableEq

/-- An abstract register: its value, and whether a probe broke it. -/
structure AReg where
  val : ℕ
  broken : Bool
  deriving DecidableEq

/-- What a command does to a register. -/
def AReg.act : Cmd → AReg → AReg
  | .idle, r => r
  | .inc, r => ⟨r.val + 1, r.broken⟩
  | .dec, r => ⟨r.val - 1, r.broken⟩
  | .probe, r => ⟨r.val, r.val = 0⟩
  | .repair, r => ⟨r.val, false⟩

/-- The answer seen at the next tick: the probe ship survives iff the value is
    not zero. Other commands send no probe. -/
def AReg.answer : Cmd → AReg → Bool
  | .probe, r => r.val ≠ 0
  | _, _ => false

variable {K S : Type*} [DecidableEq K]

open CounterMachine

/-- The controller's state: about to run `s`, or waiting for the answer of a
    probe of `r` (then go to `z` on zero, to `p` otherwise). -/
inductive Ctl (K S : Type*)
  | run (s : S)
  | wait (r : K) (z p : S)
  deriving DecidableEq

/-- A tick configuration: controller, registers, last tick's answers. -/
structure TCfg (K S : Type*) where
  ctl : Ctl K S
  regs : K → AReg
  ans : K → Bool

/-- The commands of a controller state, and its next state. -/
def control (δ : S → Act K S) : Ctl K S → (K → Bool) → Ctl K S × (K → Cmd)
  | .run s, _ => match δ s with
    | .halt => (.run s, fun _ => .idle)
    | .jump s' => (.run s', fun _ => .idle)
    | .inc r s' => (.run s', fun r' => if r' = r then .inc else .idle)
    | .dec r z p => (.wait r z p, fun r' => if r' = r then .probe else .idle)
  | .wait r z p, a =>
    if a r then (.run p, fun r' => if r' = r then .dec else .idle)
    else (.run z, fun r' => if r' = r then .repair else .idle)

/-- One tick. -/
def tstep (δ : S → Act K S) (x : TCfg K S) : TCfg K S :=
  let c := control δ x.ctl x.ans
  ⟨c.1, fun r => (x.regs r).act (c.2 r), fun r => (x.regs r).answer (c.2 r)⟩

/-- A counter-machine configuration as a tick configuration. -/
def enc (y : Cfg K S) : TCfg K S := ⟨.run y.s, fun r => ⟨y.c r, false⟩, fun _ => false⟩

/-- The configuration in the middle of a `dec`, after the probe. -/
def mid (r : K) (z p : S) (c : K → ℕ) : TCfg K S :=
  ⟨.wait r z p, fun r' => ⟨c r', if r' = r then decide (c r = 0) else false⟩,
    fun r' => if r' = r then decide (c r ≠ 0) else false⟩

/-- Reads a counter-machine configuration off a tick configuration. -/
def read (x : TCfg K S) : K → ℕ := fun r => (x.regs r).val

variable (δ : S → Act K S)

/-- The counter machine stops exactly at `halt`. -/
lemma step_eq_none {y : Cfg K S} : step δ y = none ↔ δ y.s = .halt := by
  obtain ⟨s, c⟩ := y
  simp only [step]
  rcases δ s with _ | _ | _ | ⟨r, z, p⟩ <;> simp; split_ifs <;> simp

lemma tstep_halt {y : Cfg K S} (h : δ y.s = .halt) : tstep δ (enc y) = enc y := by
  simp [tstep, enc, control, h, AReg.act, AReg.answer]

/-- One counter-machine step is one or two ticks; a `dec` passes through `mid`. -/
lemma tstep_step {y y' : Cfg K S} (h : step δ y = some y') :
    tstep δ (enc y) = enc y' ∨
      ∃ r z p, δ y.s = .dec r z p ∧ tstep δ (enc y) = mid r z p y.c ∧
        tstep δ (mid r z p y.c) = enc y' := by
  obtain ⟨s, c⟩ := y
  simp only [step] at h
  rcases hδ : δ s with _ | s' | ⟨r, s'⟩ | ⟨r, z, p⟩ <;> rw [hδ] at h
  · simp at h
  · left; simp only [Option.some.injEq] at h; subst h
    simp [tstep, enc, control, hδ, AReg.act, AReg.answer]
  · left; simp only [Option.some.injEq] at h; subst h
    simp only [tstep, enc, control, hδ, TCfg.mk.injEq, true_and]
    refine ⟨funext fun r' => ?_, funext fun r' => ?_⟩ <;>
      by_cases hr : r' = r <;> simp [hr, AReg.act, AReg.answer, Function.update]
  · right
    refine ⟨r, z, p, rfl, ?_, ?_⟩
    · simp only [tstep, enc, control, hδ, mid, TCfg.mk.injEq, true_and]
      refine ⟨funext fun r' => ?_, funext fun r' => ?_⟩ <;>
        by_cases hr : r' = r <;> simp [hr, AReg.act, AReg.answer]
    · by_cases hc : c r = 0 <;> simp only [hc, ite_true, ite_false, Option.some.injEq] at h <;> subst h <;>
        simp only [tstep, mid, control, TCfg.mk.injEq, enc, hc, decide_true, decide_false, ne_eq,
          not_true_eq_false, not_false_eq_true, ite_true, ite_false, Bool.false_eq_true, true_and] <;>
        refine ⟨funext fun r' => ?_, funext fun r' => ?_⟩ <;>
          by_cases hr : r' = r <;> simp [hr, AReg.act, AReg.answer, hc, Function.update]

/-- A run of the counter machine is a run of ticks. -/
lemma reaches_ticks {y₀ y : Cfg K S} (h : StateTransition.Reaches (step δ) y₀ y) :
    ∃ k, (tstep δ)^[k] (enc y₀) = enc y := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hs ih =>
    obtain ⟨k, hk⟩ := ih
    rcases tstep_step δ (Option.mem_def.mp hs) with h₁ | ⟨r, z, p, -, h₁, h₂⟩
    · exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, h₁]⟩
    · exact ⟨k + 2, by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk, h₁, h₂]⟩

/-- Every tick configuration is `enc y` or `mid` for a reachable `y`. -/
lemma ticks_reachable (y₀ : Cfg K S) (k : ℕ) :
    ∃ y, StateTransition.Reaches (step δ) y₀ y ∧
      ((tstep δ)^[k] (enc y₀) = enc y ∨
        ∃ r z p y', δ y.s = .dec r z p ∧ step δ y = some y' ∧
          (tstep δ)^[k] (enc y₀) = mid r z p y.c) := by
  induction k with
  | zero => exact ⟨y₀, Relation.ReflTransGen.refl, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨y, hy, hk | ⟨r, z, p, y', hδ, hs, hk⟩⟩ := ih
    · rw [Function.iterate_succ_apply', hk]
      cases hs : step δ y with
      | none =>
        have hδ : δ y.s = .halt := (step_eq_none δ).mp hs
        exact ⟨y, hy, Or.inl (tstep_halt δ hδ)⟩
      | some y' =>
        rcases tstep_step δ hs with h₁ | ⟨r, z, p, hδ, h₁, -⟩
        · exact ⟨y', hy.tail (by rw [hs]; rfl), Or.inl h₁⟩
        · exact ⟨y, hy, Or.inr ⟨r, z, p, y', hδ, hs, h₁⟩⟩
    · rw [Function.iterate_succ_apply', hk]
      rcases tstep_step δ hs with h₁ | ⟨r', z', p', hδ', -, h₂⟩
      · exfalso
        simp only [tstep, enc, control, hδ, TCfg.mk.injEq, reduceCtorEq, false_and] at h₁
      · rw [hδ] at hδ'; cases hδ'
        exact ⟨y', hy.tail (by rw [hs]; rfl), Or.inl h₂⟩

/-- **Ticks run the counter machine.** The counter machine halts from `y₀` in a
    configuration with property `P` iff at some tick the controller is halted
    in a state whose registers have property `P`. -/
theorem eval_iff_ticks (y₀ : Cfg K S) (P : Cfg K S → Prop) :
    (∃ y ∈ StateTransition.eval (step δ) y₀, P y) ↔
      ∃ k s, ((tstep δ)^[k] (enc y₀)).ctl = .run s ∧ δ s = .halt ∧
        P ⟨s, read ((tstep δ)^[k] (enc y₀))⟩ := by
  constructor
  · rintro ⟨y, hy, hP⟩
    obtain ⟨hr, hn⟩ := StateTransition.mem_eval.mp hy
    obtain ⟨k, hk⟩ := reaches_ticks δ hr
    have hδ : δ y.s = .halt := (step_eq_none δ).mp hn
    exact ⟨k, y.s, by rw [hk]; rfl, hδ, by rw [hk]; exact hP⟩
  · rintro ⟨k, s, hs, hδ, hP⟩
    obtain ⟨y, hy, hk | ⟨r, z, p, y', -, -, hk⟩⟩ := ticks_reachable δ y₀ k
    · rw [hk] at hs hP
      simp only [enc, Ctl.run.injEq] at hs
      subst hs
      refine ⟨y, StateTransition.mem_eval.mpr ⟨hy, ?_⟩, ?_⟩
      exacts [(step_eq_none δ).mpr hδ, hP]
    · rw [hk] at hs; simp [mid] at hs

end TickMachine
