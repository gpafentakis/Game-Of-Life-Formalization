import GameOfLifeFormalization.Basic
import Mathlib

def GliderOnly : GameState := {
(7,21), (8,22), (8,23), (9,21), (9,22)
}

def blinker : GameState := {(1, 2), (2, 2), (3, 2)}

def GliderGun : GameState := {
  (5, 1), (5, 2), (6, 1), (6, 2),
  (5, 11), (6, 11), (7, 11),
  (4, 12), (8, 12),
  (3, 13), (9, 13),
  (3, 14), (9, 14),
  (6, 15),
  (4, 16), (8, 16),
  (5, 17), (6, 17), (7, 17),
  (6, 18),
  (3, 21), (4, 21), (5, 21),
  (3, 22), (4, 22), (5, 22),
  (2, 23), (6, 23),
  (1, 25), (2, 25), (6, 25), (7, 25),
  (3, 35), (4, 35), (3, 36), (4, 36)
}

theorem blinker_periodic (g : GameState) (h : g = blinker) :
  periodic_structure g := by
  use 2
  constructor
  case h.left =>
    decide
  case h.right =>
    rw [h]
    decide


theorem blinker_always_alive (g : GameState) (h : g = blinker)
(n : ℕ) : (step^[n] g).Nonempty := by
    have h_non_empty :  g.Nonempty := by
      rw[h]
      decide
    have : periodic_structure g :=  blinker_periodic g h
    have : (step^[n] g).Nonempty :=  periodic_means_alive g this n h_non_empty
    simp [this]


set_option linter.flexible false in
theorem glider_propagates (g : GameState) (h : g = GliderOnly) (n : ℕ) :
    (step^[4*(n+1)] g) = g.image (fun (i, j) => (i + (n+1), j + (n+1))) := by
  have h_zero_case:  (step ( step ( step (step GliderOnly ))) ) =
  GliderOnly.image (fun (i, j) => (i + 1, j + 1)) := by
    decide
  induction n with
  | zero =>
    simp [h,h_zero_case]
    | succ n ih =>
    have h_exp : 4 * (n + 1 + 1) =  4*(n+1) + 4 := by ring
    rw [h_exp,add_comm,Function.iterate_add_apply,ih,h,GliderOnly]
    simp
    set d : ℤ × ℤ := (↑n + 1, ↑n + 1)
    have hset : ({(7 + d.1, 21 + d.2), (8 + d.1, 22 + d.2),
                  (8 + d.1, 23 + d.2), (9 + d.1, 21 + d.2),
                  (9 + d.1, 22 + d.2)} : GameState) =
                GliderOnly.image (fun x : ℤ × ℤ => x + d) := by
                  ext ⟨x, y⟩
                  simp [GliderOnly, d]
    rw [hset]
    have hstep : step (step (step (step (Finset.image (fun x => x + d) GliderOnly)))) =
                (step (step (step (step GliderOnly)))).image (fun x => x + d) := by
      iterate 4 rw [step_translate]
    simp only [hstep]
    rw [h_zero_case]
    simp only [d]
    simp [GliderOnly]
    grind

set_option linter.flexible false in
theorem glider_never_dies (g : GameState) (h : g = GliderOnly) (n : ℕ) : step^[n] g ≠ ∅ := by
    by_contra hi
    have h_dead : step^[4 *(n+1)] g ≠ ∅ := by
      simp [glider_propagates g h]
      rw [h]
      decide
    apply dead_stays_dead _ (3*n+4)    at hi
    rw [←Function.iterate_add_apply step (3 * n + 4) n] at hi
    grind
