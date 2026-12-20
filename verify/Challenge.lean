import Challenge.Life
import Challenge.Digits

/-!
# The classical statement: one finite pattern per machine

This file only *states* the target. So that no computation hides in the encoding or
the read-out, every part is fixed by `M` alone:

* **Input.** A fixed `core`, a fixed piece `hd a` for the head symbol `a = l.headI`, and one `blk`
  at position `m` of a ray `origin + m • dir`, `m` the base-`card Γ` number of the right tape
  (`CounterMachine.num`).
* **Halting.** A fixed window `haltW` shows exactly `haltP`.
* **Output.** The head symbol is a lookup on a fixed window; the rest of the tape is the position of
  the single marked cell on the ray (`CounterMachine.sym`).

Time is sampled every `tick` generations. The read-out is *eventual* (gliders still in flight at the
halt die out); since `Shows s T` fixes all of `T`, at most one `T` qualifies.
-/

/-! The statement below is a verbatim copy of `FiniteStatement.lean`; the comparator checks that the
solution's constants of these names are identical, and that the theorem at the end is proved from
`propext`, `Classical.choice` and `Quot.sound` only. -/

open Turing LifeSet

namespace FiniteStatement

/-- How a pattern shows a halted machine and its tape. -/
structure Readout (Γ : Type*) where
  haltW : Finset (ℤ × ℤ)
  haltP : Finset (ℤ × ℤ)
  headW : Finset (ℤ × ℤ)
  head : Finset (ℤ × ℤ) → Γ
  origin : ℤ × ℤ
  dir : ℤ × ℤ

variable {Γ : Type*}

namespace Readout

variable (ro : Readout Γ)

/-- The halting window shows the halting pattern. -/
def Halted (s : Set (ℤ × ℤ)) : Prop := ∀ p ∈ ro.haltW, p ∈ s ↔ p ∈ ro.haltP

/-- The ray carries exactly one marked cell, at position `m`. -/
def Holds (s : Set (ℤ × ℤ)) (m : ℕ) : Prop := ∀ j : ℕ, ro.origin + (j : ℤ) • ro.dir ∈ s ↔ j = m

/-- The pattern shows the tape `T` (head and right part). -/
def Shows [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] (s : Set (ℤ × ℤ)) (T : ListBlank Γ) : Prop :=
  (∃ w : Finset (ℤ × ℤ), (∀ p, p ∈ w ↔ p ∈ ro.headW ∧ p ∈ s) ∧ ro.head w = T.head) ∧
    ∃ m, ro.Holds s m ∧ ∀ n, CounterMachine.sym (Γ := Γ) (m / CounterMachine.base Γ ^ n %
      CounterMachine.base Γ) = T.nth (n + 1)

end Readout

/-- The right part of the initial tape, as a number. -/
noncomputable def inputPos [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] (l : List Γ) : ℕ :=
  CounterMachine.num (Tape.mk₁ l).right

/-- **Life is Turing complete, finite form.** For every Turing machine `M`
    there are a finite core, a block and head pieces, a read-out and a tick
    length such that `M` halts on `l` with output tape `T` iff, from some
    tick on, the pattern built from `l` always shows halting and shows `T`. -/
def FiniteTuringComplete : Prop :=
  ∀ (Γ Λ : Type) [Inhabited Γ] [Inhabited Λ] [Fintype Γ] [Fintype Λ] [DecidableEq Γ]
    (M : TM0.Machine Γ Λ),
    ∃ (core blk : GameState) (hd : Γ → GameState) (ro : Readout Γ) (tick : ℕ),
      ∀ (l : List Γ) (T : ListBlank Γ),
        let P : Set (ℤ × ℤ) :=
          ↑(core ∪ hd l.headI ∪ blk.image (· + (ro.origin + (inputPos l : ℤ) • ro.dir)))
        T ∈ TM0.eval M l ↔
          ∃ k, ∀ j ≥ k, ro.Halted (stepSet^[j * tick] P) ∧ ro.Shows (stepSet^[j * tick] P) T

end FiniteStatement

/-- **The Game of Life is Turing complete.** -/
theorem GameOfLife.turing_complete : FiniteStatement.FiniteTuringComplete := sorry
