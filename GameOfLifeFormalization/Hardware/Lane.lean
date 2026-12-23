import GameOfLifeFormalization.Hardware.BusBump

/-!
# Single lanes of any length, and delay lines

Chains of the lane units of `BusBump.lean`: `LaneUnit.chain_exists` (`n` jogs, any total delay in
range) and `skewer_exists` (any skew `≥ minSkew`, `8 ∣ S`).
-/

set_option linter.unusedSimpArgs false

-- Literal arithmetic, so that `simp only [consts]` turns derived constants into numerals.
attribute [consts] Nat.reduceAdd Nat.reduceSub Nat.reduceMul Nat.reduceDiv Int.reduceAdd
  Int.reduceSub Int.reduceMul Int.reduceNeg Int.reduceDiv Int.reduceToNat Nat.cast_ofNat

namespace LaneUnit

/-- `n` jogs with delays summing to `A`: skew `1272n - 8A`, length `474n - 30 + 4A`. By
    induction on `n`, peeling one jog with delay `min 14 (A - 3(n-1))`. -/
theorem chain_exists (n A : ℕ) (hn : 1 ≤ n) (hA : 3 * n ≤ A) (hA' : A ≤ 14 * n) :
    ∃ U : LaneUnit kitG, U.skew = 1272 * (n : ℤ) - 8 * A ∧ (U.X : ℤ) = 474 * n - 30 + 4 * A := by
  induction n generalizing A with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst h0
      exact ⟨jogU A (by omega) (by omega), by rw [jogU_skew]; push_cast; ring,
        by rw [jogU_X]; push_cast; ring⟩
    · set a := min 14 (A - 3 * n) with ha
      obtain ⟨V, hVs, hVX⟩ := ih (A - a) (by omega) (by omega) (by omega)
      refine ⟨(jogU a (by omega) (by omega)).seq V, ?_, ?_⟩
      · rw [seq_skew, jogU_skew, hVs]; push_cast; omega
      · rw [seq_X]; push_cast; rw [jogU_X, hVX]; push_cast; (simp only [consts] at *; omega)

/-- A jog's skew `1272 - 8a` (`jogU_skew`) over its delays `3 ≤ a ≤ 14`: from `skewLo` to
    `skewHi`. -/
@[consts] def skewLo : ℕ := 1272 - 8 * 14
@[consts] def skewHi : ℕ := 1272 - 8 * 3

/-- The smallest skew a skewer makes: `n` jogs make every multiple of 8 from `n skewLo` to
    `n skewHi`, and from `n = (skewHi - 9) / (skewHi - skewLo)` on (the least `n` with
    `n skewHi + 8 ≥ (n + 1) skewLo`) these ranges meet, so every multiple of 8 from `n skewLo` up
    is made. -/
@[consts] def minSkew : ℕ := skewLo * ((skewHi - 9) / (skewHi - skewLo))

/-- **Skewer.** Every skew `S ≥ minSkew` with `8 ∣ S` is a chain of jogs, at most `2S/3` long. -/
theorem skewer_exists (S : ℕ) (h8 : 8 ∣ S) (hS : minSkew ≤ S) :
    ∃ U : LaneUnit kitG, U.skew = S ∧ 3 * U.X ≤ 2 * S := by
  obtain ⟨s, rfl⟩ := h8
  simp only [consts] at hS
  set n := (s + 155) / 156 with hn
  obtain ⟨U, hUs, hUX⟩ := chain_exists n (159 * n - s) (by omega) (by omega) (by omega)
  refine ⟨U, ?_, ?_⟩
  · rw [hUs]; push_cast; omega
  · have : (3 * U.X : ℤ) ≤ 2 * (8 * s) := by rw [hUX]; (simp only [consts] at *; omega)
    exact_mod_cast this

end LaneUnit
