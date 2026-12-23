import GameOfLifeFormalization.Hardware.KitBlocks
import GameOfLifeFormalization.Hardware.ZoneCore
import Mathlib.Tactic.DeriveFintype

/-!
# The controller

One standard block (`life_computes`) computing a tick of `TickMachine.control` for `δ`. Lane `ℓ` is
on row `P ℓ` (`P = kitG.P`): `[0, 3)` the answers (zone `z` on lane `2 − z`), `false` out; `[3, 5)`
dummies; `[5 + 110 z, +14)` gated group `z` (register `regOf z`), lane `5 + 110 z + m` carrying the
zone's input `gperm m` (`ZoneModule.inPort`), other lanes of `[5, lp0)` dummies; `[lp0, nIn)` the
looped lanes (one-hot state, halt bit, one-hot display); `nIn` the constant lane, then looped
ancillas. `out c a j` is lane `j`'s output; `ctrl_exists` gives the block.
-/

open TickMachine CounterMachine LGate

deriving instance Fintype for TickMachine.Ctl

namespace Controller

variable {S V : Type} [Fintype S] [DecidableEq S] [Inhabited S] [Fintype V] [DecidableEq V]
  [Inhabited V] (δ : S → Act Reg S) (disp : S → V)

instance : Inhabited (Ctl Reg S) := ⟨.run default⟩

variable (S V) in
/-- Lanes of the one-hot control state. -/
abbrev nC : ℕ := Fintype.card (Ctl Reg S)
variable (V) in
/-- Lanes of the display. -/
abbrev nV : ℕ := Fintype.card V
variable (S V) in
/-- Looped lanes (without the constant). -/
abbrev nL : ℕ := nC S + 1 + nV V
/-- The first looped lane: below zone 2's gated group (lanes `225 … 238`). -/
abbrev lp0 : ℕ := 245
variable (S V) in
/-- The lanes before the constant. -/
abbrev nIn : ℕ := lp0 + nL S V

lemma ctl_lt {i : ℕ} (h : i < nC S) : lp0 + i < nIn S V := by unfold nIn nL; omega

/-- The zone input carried by lane `m` of a gated group: inputs `0 … 12` run upward
    from lane `12`, input `13` (the probe) is lane `13`. An involution of `[0, 14)`. -/
def gperm (m : ℕ) : ℕ := 12 - m + 13 * (m / 13)

/-- The register of gated group `g`. -/
def regOf : Fin 3 → Reg := ![.L, .R, .S]

/-- The group of a register. -/
def grpOf : Reg → Fin 3
  | .L => 0
  | .R => 1
  | .S => 2

/-- One-hot code. -/
noncomputable def codeOf {T : Type} [Fintype T] (t : T) (i : ℕ) : Bool := decide ((Fintype.equivFin T t : ℕ) = i)

/-- Halted controller state. -/
def haltedB : Ctl Reg S → Bool
  | .run s => match δ s with
    | .halt => true
    | _ => false
  | .wait .. => false

lemma haltedB_iff (c : Ctl Reg S) : haltedB δ c = true ↔ ∃ s, c = .run s ∧ δ s = .halt := by
  cases c with
  | run s => cases h : δ s <;> simp [haltedB, h]
  | wait => simp [haltedB]

/-- What the display shows. -/
def dispC : Ctl Reg S → V
  | .run s => disp s
  | .wait .. => default

/-- The looped bits of a controller state. -/
noncomputable def loopBit (c : Ctl Reg S) (i : ℕ) : Bool :=
  if i < nC S then codeOf c i
  else if i = nC S then haltedB δ c
  else codeOf (dispC disp c) (i - nC S - 1)

/-- The gated pulses of a command (factories, then the probe). -/
def gbit (c : Cmd) (i : ℕ) : Bool :=
  if i < 13 then decide (∃ k ∈ ZoneCore.opF c, (k : ℕ) = i) else decide (c = .probe)

/-- **The controller's output on lane `j`.** -/
noncomputable def out (c : Ctl Reg S) (a : Reg → Bool) (j : ℕ) : Bool :=
  if j < 5 then false
  else if h : j < 239 then
    (if (j - 5) % 110 < 14 then
      gbit ((control δ c a).2 (regOf ⟨(j - 5) / 110, by omega⟩)) (gperm ((j - 5) % 110))
    else false)
  else if j < lp0 then false
  else if j < nIn S V then loopBit δ disp (control δ c a).1 (j - lp0)
  else true

/-- The control state on the lanes (any state, if they hold no code). -/
noncomputable def readCtl (x : Fin (nIn S V) → Bool) : Ctl Reg S := by
  classical
  exact if h : ∃ c : Ctl Reg S, ∀ i : Fin (nC S), x ⟨lp0 + i, ctl_lt i.isLt⟩ = codeOf c i
    then h.choose else default

/-- The answers on the lanes. -/
def readAns (x : Fin (nIn S V) → Bool) (r : Reg) : Bool := x ⟨2 - grpOf r, by have := (grpOf r).isLt; unfold nIn lp0; omega⟩

variable (S V) in
/-- The controller as a Boolean function. -/
noncomputable def fn : BFun (nIn S V) (nIn S V + 1) :=
  fun x j => out δ disp (readCtl x) (readAns x) j

lemma readCtl_eq {x : Fin (nIn S V) → Bool} {c : Ctl Reg S}
    (h : ∀ i : Fin (nC S), x ⟨lp0 + i, ctl_lt i.isLt⟩ = codeOf c i) : readCtl x = c := by
  have he : ∃ c' : Ctl Reg S, ∀ i : Fin (nC S), x ⟨lp0 + i, ctl_lt i.isLt⟩ = codeOf c' i := ⟨c, h⟩
  rw [readCtl, dif_pos he]
  have h1 := (he.choose_spec (Fintype.equivFin _ c)).symm.trans (h (Fintype.equivFin _ c))
  simp only [codeOf, decide_true, decide_eq_true_eq] at h1
  exact (Fintype.equivFin _).injective (Fin.ext h1)

/-- **The controller block.** -/
theorem ctrl_exists : ∃ a : ℕ, ∃ B : StdBlock kitG (nIn S V + 1 + a),
    ∀ x : Fin (nIn S V + 1 + a) → Bool, x ⟨nIn S V, by omega⟩ = true →
      step^[B.g.latency] (signals (fun i => kitG.lane i 0) x ∪ B.g.body)
          = B.g.body ∪ signals (fun i => kitG.lane i B.X) (B.g.fn x) ∧
      ∀ (j : ℕ) (hj : j < nIn S V + 1),
        B.g.fn x ⟨j, by omega⟩ = out δ disp (readCtl (V := V) fun i => x ⟨i, by have := i.isLt; omega⟩)
          (readAns (S := S) (V := V) fun i => x ⟨i, by have := i.isLt; omega⟩) j := by
  obtain ⟨a, B, _hm, h⟩ := life_computes (fn S V δ disp)
  exact ⟨a, B, fun x hx => ⟨(h x hx).1, fun j hj => (h x hx).2 j hj⟩⟩

end Controller
