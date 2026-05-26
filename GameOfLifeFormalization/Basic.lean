import Mathlib
import Std
open Std

abbrev GameState := Finset (ℤ × ℤ)

def neighborOffsets : List (ℤ × ℤ) :=
  [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]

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

theorem no_life_from_nothing (g : GameState) (h : g = ∅) :
((step g) = ∅) := by
    rw[h]
    decide

theorem dead_stays_dead (g : GameState) (n : ℕ)
    (h : g = ∅) :
     (step^[n] g) = ∅ := by
  induction n with
  | zero =>
    simp [h]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      apply no_life_from_nothing
      exact ih
structure BoundingBox where
  xMin : ℤ
  xMax : ℤ
  yMin : ℤ
  yMax : ℤ

def BoundingBox.contains (b : BoundingBox) (p : ℤ × ℤ) : Bool :=
  decide (b.xMin ≤ p.1) && decide (p.1 ≤ b.xMax) &&
  decide (b.yMin ≤ p.2) && decide (p.2 ≤ b.yMax)

def periodic_structure (g : GameState) : Prop :=
  ∃ k : ℕ, k > 1 ∧ step^[k] g = g

lemma periodic_iterate (g : GameState) (k : ℕ) (hk : step^[k] g = g) (n : ℕ) :
    step^[n * k] g = g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hk, ih]

theorem periodic_means_alive (g : GameState) (hp : periodic_structure g) (n : ℕ)
    (h : g.Nonempty) : (step^[n] g).Nonempty := by
  by_contra hi
  obtain ⟨k, hk_pos, hk_eq⟩ := hp
  have hnk : step^[n * k] g = g := periodic_iterate g k hk_eq n
  have hlive : (step^[n * k] g).Nonempty :=  by simpa [hnk] using h
  simp only [Finset.not_nonempty_iff_eq_empty] at hi
  apply dead_stays_dead _ _ at hi
  rw [← Function.iterate_add_apply step (n*(k-1)) n] at hi
  rw [Nat.mul_sub_left_distrib,mul_one,Nat.sub_add_cancel] at hi
  · rw [hi] at hlive
    contradiction
  nlinarith

def printGameState (s : GameState) (square_size : ℕ) : IO Unit := do
  for i in List.range square_size do
    let mut row := ""
    for j in List.range square_size do
      if ((i : ℤ), (j : ℤ)) ∈ s then
        row := row ++ "@"
      else
        row := row ++ "."
    IO.println row
