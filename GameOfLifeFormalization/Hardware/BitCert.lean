import GameOfLifeFormalization.Hardware.Circuit

/-!
# Board certificates the kernel can check

`certifyBV`: a run of a pattern is certified by its board. The side conditions are those of
`BitCore`: the pattern and the target lie in the board, and one walk of the bit board (`runOK`)
keeps the ring clear and ends at the target's bits. They are stated as one proposition, discharged by
`simp (disch := decide) only [bitcert]` (unions split, tiles placed by their `_sub` and `_enc`
facts, small patterns cell by cell) and then the kernel, which checks the walk.
-/

instance (b c : BoundingBox) : Decidable (b.Sub c) :=
  inferInstanceAs (Decidable (c.xMin ≤ b.xMin ∧ b.xMax ≤ c.xMax ∧ c.yMin ≤ b.yMin ∧ b.yMax ≤ c.yMax))

instance (b c : BoundingBox) : Decidable (BoxSep b c) :=
  inferInstanceAs (Decidable (b.xMax + 2 < c.xMin ∨ c.xMax + 2 < b.xMin ∨
    b.yMax + 2 < c.yMin ∨ c.yMax + 2 < b.yMin))

instance (as bs : List BoundingBox) : Decidable (BoxesSep as bs) :=
  inferInstanceAs (Decidable (∀ a ∈ as, ∀ b ∈ bs, BoxSep a b))

/-- The box of the signal at port `p`: the LWSS (`LWSSOnly`, 4 × 5 cells) after
`p.lag` steps, turned to `p.dir` and moved to `p.phase`. In its own frame the LWSS advances
one cell every two steps and moves one cell sideways and back every four. -/
def Port.shipBox (p : Port) : BoundingBox :=
  let f : ℤ := ((p.lag : ℤ) + 1) / 2
  let s : ℤ := f % 2
  let a := p.dir.rot (s, f)
  let b := p.dir.rot (3 + s, 4 + f)
  ⟨min a.1 b.1 + p.phase.1, max a.1 b.1 + p.phase.1, min a.2 b.2 + p.phase.2, max a.2 b.2 + p.phase.2⟩

/-- The certificate board of a tile: the tile's box and the signals at its ports, with a
margin of 3 cells (the ring a run must keep clear, and a cell of slack). -/
def tileBoard (b : BoundingBox) (ps : List Port) : BoundingBox :=
  expandBBox (b.hull (ps.map Port.shipBox)) 3

open BitCert in
/-- **A board certificate the kernel can check**: the pattern `g` and the target `t` lie in
    the board `b`, and one walk of the bit board from `g`'s bits keeps the ring clear and
    ends at `t`'s bits. Then the run stays in `b` and ends at `t`. -/
theorem certifyBV (g : GameState) (b : BoundingBox) (n : ℕ) (t : GameState)
    (h : (0 < b.cols ∧ 0 ≤ b.xMax - b.xMin ∧ 0 ≤ b.yMax - b.yMin) ∧
      (∀ p ∈ g, b.contains p = true) ∧ (∀ p ∈ t, b.contains p = true) ∧
      runOK b n (finsetToBitVec g b) (finsetToBitVec t b) = true) :
    StaysIn g [b] n ∧ step^[n] g = t := by
  obtain ⟨⟨hcols, hv, hv2⟩, hin, ht, hrun⟩ := h
  obtain ⟨hclear, hfin⟩ := runOK_spec b n _ _ hrun
  refine ⟨StaysIn.of_box fun k hk p hp => ?_, ?_⟩
  · exact (BoundingBox.contains_iff b p).mp
      (bitvecToFinset_in (decode_iterate b g n hcols hv hv2 hin hclear k hk ▸ hp))
  · rw [decode_iterate b g n hcols hv hv2 hin hclear n le_rfl, hfin, decode_eq b t hv hv2 ht]
