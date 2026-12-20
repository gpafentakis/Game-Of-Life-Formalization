import Mathlib.Dynamics.PeriodicPts.Defs

open Std

/-!
# The Game of Life on finite patterns

A pattern is a finite set of live cells (`GameState`); `step` is one generation of B3/S23, computed
from the eight `neighborOffsets`. `LifeInfinite.lean` extends the rule to arbitrary cell sets.
-/

abbrev GameState := Finset (ℤ × ℤ)

def neighborOffsets : List (ℤ × ℤ) := [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]

def liveNeighbors (s : GameState) (i j : ℤ) : ℕ :=
  (neighborOffsets.filter fun d =>
    (i + d.1, j + d.2) ∈ s).length

def step (s : GameState) : GameState :=
  let candidates : Finset (ℤ × ℤ) :=
    s.biUnion (fun (i, j) =>
      {(i, j)} ∪ (neighborOffsets.map (fun p => (i + p.1, j + p.2))).toFinset)
  candidates.filter (fun (i, j) =>
    let n := liveNeighbors s i j
    if (i, j) ∈ s then n == 2 || n == 3 else n == 3)

theorem dead_stays_dead (g : GameState) (n : ℕ) (h : g = ∅) : step^[n] g = ∅ :=
  h ▸ Function.iterate_fixed (by simp [step] : step ∅ = ∅) n

structure BoundingBox where
  xMin : ℤ
  xMax : ℤ
  yMin : ℤ
  yMax : ℤ
  deriving DecidableEq

def BoundingBox.contains (b : BoundingBox) (p : ℤ × ℤ) : Bool :=
  decide (b.xMin ≤ p.1) && decide (p.1 ≤ b.xMax) &&
  decide (b.yMin ≤ p.2) && decide (p.2 ≤ b.yMax)

def restrictToBox (s : GameState) (b : BoundingBox) : GameState := s.filter (fun p => b.contains p)

lemma restrictToBox_eq_self (s : GameState) (b : BoundingBox) (hs : ∀ p ∈ s, b.contains p = true) :
    restrictToBox s b = s := by
  simp [restrictToBox]
  grind

lemma periodic_iterate (g : GameState) (k : ℕ) (hk : step^[k] g = g) (n : ℕ) : step^[n * k] g = g :=
  Function.IsPeriodicPt.const_mul hk n

def expandBBox (b : BoundingBox) (pad : Int) : BoundingBox := {
  xMin := b.xMin - pad,
  xMax := b.xMax + pad,
  yMin := b.yMin - pad,
  yMax := b.yMax + pad
}
