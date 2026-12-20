import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring.RingNF

/-!
# Challenge, part 2: tapes as numbers

A verbatim copy of the `Digits` section of `Logic/CounterMachine.lean`, up to `num`, with the same
imports, so it elaborates to the same constants. A half-tape is read as a base-`|Γ|` number, least
significant digit first, the blank being digit 0.
-/

open Turing

set_option linter.unusedSectionVars false

namespace CounterMachine

variable {K S : Type*} [DecidableEq K]

section Digits

variable {Γ : Type*} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ]

/-- The number of symbols, the base. -/
abbrev base (Γ : Type*) [Fintype Γ] : ℕ := Fintype.card Γ

lemma base_pos : 0 < base Γ := Fintype.card_pos

/-- A numbering of the symbols with the blank first. -/
noncomputable def code : Γ ≃ Fin (base Γ) :=
  (Fintype.equivFin Γ).trans (Equiv.swap (Fintype.equivFin Γ default) ⟨0, base_pos⟩)


/-- The digit of a symbol. -/
noncomputable def digit (a : Γ) : ℕ := (code a : ℕ)

/-- The symbol of a digit (blank beyond the base). -/
noncomputable def sym (n : ℕ) : Γ := if h : n < base Γ then code.symm ⟨n, h⟩ else default

/-- The number of a list of symbols, least significant first. -/
noncomputable def numL (l : List Γ) : ℕ := l.foldr (fun a n => digit a + base Γ * n) 0

lemma numL_append_blanks (l : List Γ) (k : ℕ) : numL (l ++ List.replicate k default) = numL l := by
  have h0 : numL (List.replicate k (default : Γ)) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, numL, List.foldr_cons, ← numL, ih]; simp [digit, code, Equiv.swap_apply_left]
  induction l with
  | nil => simpa using h0
  | cons a l ih => simp only [List.cons_append, numL, List.foldr_cons] at ih ⊢; rw [ih]

/-- The number of a half-tape. Padding with blanks does not change it. -/
noncomputable def num (L : ListBlank Γ) : ℕ :=
  L.liftOn numL (by rintro a _ ⟨k, rfl⟩; exact (numL_append_blanks a k).symm)

end Digits

end CounterMachine
