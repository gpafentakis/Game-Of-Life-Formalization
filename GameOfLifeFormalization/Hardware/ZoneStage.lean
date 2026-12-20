import GameOfLifeFormalization.Hardware.Envelope
import GameOfLifeFormalization.Hardware.ZoneCore

/-!
# A zone stage: the feed, then the core

The feed of a zone is an `LGate` whose boxes are covered by a few envelope boxes per lane. The
core's regions are sets cut out by linear inequalities (`ZoneCore.Geo.strip`, `rest`, the factory
boxes, the probe box). This file turns "the envelope box avoids the region" into decidable
conditions on the four numbers of the box, proved once by `omega`. Then the zone is `SGate.seq
(ofLGate feed) core`.
-/

open Device LifeSet Register RegisterTable

namespace ZoneStage

open ZoneCore

variable (G : ZoneCore.Geo)

/-- A box far from the strip: by lane (`col - row`) or by diagonal
    (`row + col`), using the two parts of the strip; or wholly above the strip's
    first row (`σL - 22`) or west of its first column (`σL - 24`). -/
def FarStrip (b : BoundingBox) : Prop :=
  35 ≤ b.yMin - b.xMax ∨ b.yMax - b.xMin ≤ -40 ∨ b.xMax + b.yMax + 6 ≤ 2 * G.σL - 14 ∨
    ((18 ≤ b.yMin - b.xMax ∨ b.yMax - b.xMin ≤ -19) ∧ b.xMax + b.yMax + 6 ≤ table.lo) ∨
    b.xMax + 26 ≤ G.σL ∨ b.yMax + 28 ≤ G.σL

instance (b : BoundingBox) : Decidable (FarStrip G b) := by unfold FarStrip; infer_instance

lemma far_strip {b : BoundingBox} (h : FarStrip G b) {p q : ℤ × ℤ} (hp : InBox b p)
    (hq : q ∈ G.strip) : Far p q := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨hd, hl₁, hl₂, hl⟩ := hq
  unfold Far
  unfold dg at hd hl
  unfold lane at hl₁ hl₂ hl
  unfold FarStrip at h; rw [tb_lo] at h hl
  rcases h with h | h | h | ⟨h | h, h'⟩ | h | h <;> omega

/-- A box far from `rest`: far from the strip, or above row 3 and far from the origin box. -/
def FarRest (b : BoundingBox) : Prop := FarStrip G b ∨ (b.xMax ≤ 0 ∧ BoxSep b ⟨-4, 1, -4, 1⟩)

instance (b : BoundingBox) : Decidable (FarRest G b) := by unfold FarRest; infer_instance

lemma far_rest {b : BoundingBox} (h : FarRest G b) {p q : ℤ × ℤ} (hp : InBox b p)
    (hq : q ∈ rest G) : Far p q := by
  rcases h with h | ⟨h₁, h₂⟩
  · exact far_strip G h hp hq.1
  · rcases hq.2 with hq | hq
    · obtain ⟨-, h2, -, -⟩ := hp
      unfold Far; omega
    · exact far_of_boxes h₂ hp (by simp only [obox, Set.mem_setOf_eq] at hq; exact hq)

/-- A box far from the core's work: the strip, every factory box, the probe box. -/
def FarProcs (b : BoundingBox) : Prop :=
  FarStrip G b ∧ (∀ k : Fin 13, BoxSep b ((Factory.box (fKind k)).translate (G.off k))) ∧
    BoxSep b ⟨-6, 3, -32, 2 * (G.M : ℤ) + 4⟩

instance (b : BoundingBox) : Decidable (FarProcs G b) := by unfold FarProcs; infer_instance

lemma far_procs {b : BoundingBox} (h : FarProcs G b) {p q : ℤ × ℤ} (hp : InBox b p)
    (hq : q ∈ procs G) : Far p q := by
  obtain ⟨hs, hf, hb⟩ := h
  rcases hq with (hq | hq) | hq
  · exact far_strip G hs hp hq
  · obtain ⟨_, ⟨k, rfl⟩, hq⟩ := hq
    exact far_of_boxes (hf k) hp hq
  · exact far_of_boxes hb hp (by simp only [Geo.pbox, Set.mem_setOf_eq] at hq; exact hq)

lemma farSets_rest {bs : List BoundingBox} (h : ∀ b ∈ bs, FarRest G b) :
    FarSets (SGate.boxSet bs) (rest G) := by
  rintro p ⟨b, hb, hp⟩ q hq
  exact far_rest G (h b hb) hp hq

lemma farSets_procs {bs : List BoundingBox} (h : ∀ b ∈ bs, FarProcs G b) :
    FarSets (SGate.boxSet bs) (procs G) := by
  rintro p ⟨b, hb, hp⟩ q hq
  exact far_procs G (h b hb) hp hq

lemma boxSet_mono {bs E : List BoundingBox} (h : LGate.Covered bs E) : SGate.boxSet bs ⊆ SGate.boxSet E := by
  rintro p ⟨b, hb, hp⟩
  obtain ⟨e, he, hbe⟩ := h b hb
  exact ⟨e, he, InBox.mono hp hbe⟩

lemma rest_sub_procs : rest G ⊆ procs G := fun _ hp => Or.inl (Or.inl hp.1)

/-- **A zone.** A feed whose outputs are the core's inputs, its bodies covered by `ET` (far from the
    core's work) and its work by `EP` (far from the core's resting train), followed by the core. -/
noncomputable def zone {n : ℕ} (F : LGate n 40) (hp : F.period ∣ Kit.period) (hL : Kit.period ∣ F.latency)
    (hio : F.out = G.inp) (ET EP : List BoundingBox) (hT : LGate.Covered F.tight ET)
    (hP : LGate.Covered F.procs EP) (hET : ∀ b ∈ ET, FarProcs G b)
    (hEP : ∀ b ∈ EP, FarRest G b) : SGate n 1 :=
  SGate.seq (SGate.ofLGate F hp hL) (core G) hio
    ((farSets_rest G hEP).mono (boxSet_mono hP) le_rfl)
    ((farSets_procs G hET).mono (boxSet_mono hT) le_rfl)
    ((farSets_procs G hET).mono (boxSet_mono hT) (rest_sub_procs G))

end ZoneStage
