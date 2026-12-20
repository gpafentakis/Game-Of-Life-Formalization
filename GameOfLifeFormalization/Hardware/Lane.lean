import GameOfLifeFormalization.Hardware.BusBump

/-!
# Single lanes of any length, and delay lines

Chains of the lane units of `BusBump.lean`: `LaneUnit.chain_exists` (`n` jogs, any total delay in
range; `jogU 1 10` costs 816, twice the lane spacing, the delay unit of the zone feed) and
`skewer_exists` (any skew `≥ minSkew`, `8 ∣ S`).
-/

set_option linter.unusedSimpArgs false

namespace LaneUnit

/-- `n` jogs, `k` of them tall (`m = 2`), with delays summing to `A`: skew
    `896n + 120k - 8A`, length `422n - 30 + 4A`. By induction on `n`, peeling
    one jog with delay `min 14 (A - 2(n-1))`. -/
theorem chain_exists (n k A : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) (hA : 2 * n ≤ A) (hA' : A ≤ 14 * n) :
    ∃ U : LaneUnit kitG, U.skew = 896 * (n : ℤ) + 120 * k - 8 * A ∧
      (U.X : ℤ) = 422 * n - 30 + 4 * A := by
  induction n generalizing k A with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst h0
      have hm : 1 ≤ 1 + k := by omega
      have hm' : 1 + k ≤ 2 := by omega
      refine ⟨jogU (1 + k) A hm hm' (by omega) (by omega), ?_, ?_⟩
      · rw [jogU_skew]; push_cast; ring
      · rw [jogU_X]; push_cast; ring
    · set a := min 14 (A - 2 * n) with ha
      set m := if k = 0 then 1 else 2 with hm
      have hm1 : 1 ≤ m := by rw [hm]; split_ifs <;> omega
      have hm2 : m ≤ 2 := by rw [hm]; split_ifs <;> omega
      obtain ⟨V, hVs, hVX⟩ := ih (k - (m - 1)) (A - a) (by omega)
        (by rw [hm]; split_ifs <;> omega) (by omega) (by omega)
      refine ⟨(jogU m a hm1 hm2 (by omega) (by omega)).seq V, ?_, ?_⟩
      · rw [seq_skew, jogU_skew, hVs]
        rw [hm]; split_ifs with hk0
        · subst hk0; push_cast; omega
        · push_cast; omega
      · rw [seq_X]; push_cast; rw [jogU_X, hVX]; push_cast; (simp only [consts] at *; omega)

/-- The smallest skew a skewer makes. -/
@[consts] def minSkew : ℕ := 3136

/-- **Skewer.** Every skew `S ≥ minSkew` with `8 ∣ S` is a chain of jogs, at most `2S/3` long. -/
theorem skewer_exists (S : ℕ) (h8 : 8 ∣ S) (hS : minSkew ≤ S) :
    ∃ U : LaneUnit kitG, U.skew = S ∧ 3 * U.X ≤ 2 * S := by
  obtain ⟨s, rfl⟩ := h8
  set n := max 4 ((s + 124) / 125) with hn
  set k := (s + 14 - 110 * n) / 15 with hk
  set A := 112 * n + 15 * k - s with hA
  obtain ⟨U, hUs, hUX⟩ := chain_exists n k A (by omega) (by omega) (by omega) (by (simp only [consts] at *; omega))
  refine ⟨U, ?_, ?_⟩
  · rw [hUs]; push_cast; omega
  · have : (3 * U.X : ℤ) ≤ 2 * (8 * s) := by rw [hUX]; (simp only [consts] at *; omega)
    exact_mod_cast this

end LaneUnit
