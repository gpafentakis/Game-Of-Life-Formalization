import GameOfLifeFormalization.Hardware.Chain
import GameOfLifeFormalization.Hardware.Lane

/-!
# Pieces for long lanes

The pieces of the looped lanes and the return routes, each with one
envelope box:

* the four right turns `ES`, `SW`, `WN`, `NE` (delay 0, all ports lag 0);
* a skewer of skew `S` and any admissible length (`skewerX`), as an east piece;
* a whole chain delayed by `k ≤ 4` generations (`Piece.delay`), which changes the lag of both ends.
-/

namespace LGate

namespace Piece

/-- A piece started `k ≤ 4` generations later, when the ends of its lane are
    clear of its bodies for one period. -/
def delaySpec (a : Piece) (k : ℕ) (hk : k ≤ 4)
    (hi : BoxesSep [(a.g.inp 0).corridor 1] a.T) (ho : BoxesSep [(a.g.out 0).corridor 1] a.T) :
    a.g.DelaySpec k where
  Mk := 1
  hMk := by omega
  in_body i := by rw [fin1 i]; exact BoxesSep.of_covered (Covered.refl _) a.hT hi
  out_body j := by rw [fin1 j]; exact BoxesSep.of_covered (Covered.refl _) a.hT ho

/-- **The piece `k` generations later.** -/
def delay (a : Piece) (k : ℕ) (hk : k ≤ 4)
    (hi : BoxesSep [(a.g.inp 0).corridor 1] a.T) (ho : BoxesSep [(a.g.out 0).corridor 1] a.T) :
    Piece where
  __ := a
  g := a.g.delay k (a.delaySpec k hk hi ho)
  P := a.P ++ a.T ++ [(a.g.out 0).corridor 1]
  hT := a.hT
  hP := by
    intro b hb
    change b ∈ a.g.procs ++ (a.g.tight ++ List.ofFn fun j => (a.g.out j).corridor 1) at hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨e, he, hs⟩ := a.hP b hb
      exact ⟨e, List.mem_append_left _ (List.mem_append_left _ he), hs⟩
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨e, he, hs⟩ := a.hT b hb
      exact ⟨e, List.mem_append_left _ (List.mem_append_right _ he), hs⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      rw [fin1 j]; unfold BoundingBox.Sub; omega

lemma delay_inp (a : Piece) (k hk hi ho) : (a.delay k hk hi ho).g.inp 0 = (a.g.inp 0).later k := rfl
lemma delay_out (a : Piece) (k hk hi ho) : (a.delay k hk hi ho).g.out 0 = (a.g.out 0).later k := rfl

/-- The band of a one-lane unit of length `X`: bodies. -/
def unitT (X : ℕ) : BoundingBox := ⟨-kitG.A₁, kitG.A₂, 10, (X : ℤ) - 3⟩
/-- The band of a one-lane unit of length `X`: work. -/
def unitP (X : ℕ) : BoundingBox := ⟨-kitG.A₁, kitG.A₂, -3, (X : ℤ) + 8⟩

/-- A one-lane unit of the kit bus as a piece. -/
def ofUnit (U : LaneUnit kitG) : Piece where
  __ := U
  T := [unitT U.X]
  P := [unitP U.X]
  hT b hb := by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := U.htight b hb
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [kitG] at h₁ h₂
    simp only [BoundingBox.Sub, unitT, kitG_A₁, kitG_A₂]; push_cast at *; omega
  hP b hb := by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := U.hprocs b hb
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [kitG] at h₁ h₂
    simp only [BoundingBox.Sub, unitP, kitG_A₁, kitG_A₂]; push_cast at *; omega

/-- **A skewer of any length**: skew `S`, length `X`, when the latency
    `2X + S` is a multiple of 60 and there is room. -/
theorem skewerX (S X : ℕ) (h8 : 8 ∣ S) (hS : LaneUnit.minSkew ≤ S) (h60 : Kit.period ∣ 2 * X + S)
    (hroom : 2 * S + 180 ≤ 3 * X) : ∃ U : LaneUnit kitG, U.skew = S ∧ U.X = X := by
  obtain ⟨U, hUs, hUX⟩ := LaneUnit.skewer_exists S h8 hS
  have hUl : (U.g.latency : ℤ) = S + 2 * U.X := by
    have := hUs; simp only [LaneUnit.skew] at this; omega
  have hU60 := U.hlat
  set N : ℤ := X - U.X - 30 with hN
  have hN30 : (Kit.pitch : ℤ) ∣ N := by
    have : (Kit.period : ℤ) ∣ (U.g.latency : ℤ) := by exact_mod_cast hU60
    have : (Kit.period : ℤ) ∣ 2 * (X : ℤ) + S := by exact_mod_cast h60
    simp only [consts] at *; omega
  have hN₀ : 30 ≤ N := by omega
  set n : ℕ := (N / 2).toNat with hn
  have hn15 : Kit.ships ∣ n := by
    obtain ⟨t, ht⟩ := hN30
    exact ⟨t.toNat, by simp only [consts] at *; omega⟩
  have hn₀ : Kit.ships ≤ n := by simp only [consts] at *; omega
  refine ⟨U.seq (LaneUnit.ray kitG n hn15 hn₀), ?_, ?_⟩
  · rw [LaneUnit.seq_skew, LaneUnit.ray_skew, hUs]; ring
  · simp only [LaneUnit.seq_X, LaneUnit.ray_X, consts] at *; omega

end Piece

end LGate
