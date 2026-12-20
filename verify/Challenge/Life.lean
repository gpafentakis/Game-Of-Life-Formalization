import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic

open Std

/-!
# Challenge, part 1: the Game of Life

Verbatim copies of `GameState`, `neighborOffsets` (`Basic.lean`) and `LifeSet.nbrs`,
`LifeSet.stepSet` (`LifeInfinite.lean`), with the same imports. `stepSet` is the B3/S23 rule on an
arbitrary, possibly infinite, set of cells.
-/

abbrev GameState := Finset (ℤ × ℤ)

def neighborOffsets : List (ℤ × ℤ) := [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]

namespace LifeSet

open Classical in
/-- Live neighbours of `p` in a set of cells. -/
noncomputable def nbrs (S : Set (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  (neighborOffsets.filter fun d => decide ((p.1 + d.1, p.2 + d.2) ∈ S)).length

/-- One generation of Life on a set of cells. -/
def stepSet (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {p | (p ∈ S ∧ (nbrs S p = 2 ∨ nbrs S p = 3)) ∨ (p ∉ S ∧ nbrs S p = 3)}

end LifeSet
