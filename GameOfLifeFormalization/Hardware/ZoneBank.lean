import GameOfLifeFormalization.Hardware.OddTree
import GameOfLifeFormalization.Hardware.Regions

noncomputable section

/-!
# The middle stage

The three zones, zone `z` moved to `dz z = (zoneRow + zonePitch z, xo + Lg + zoneReach)`, and the
token's three return rays `tm`, all ticking in `zoneTick`. Nothing is constructed: a zone is
`ZoneModule.zone` from *some* feed (`ZoneModule.FeedSpec`), seen through `Regions.zones_far` and
`Regions.Z_tight_procs`; a ray is a bare `Piece.ray`.
-/

set_option linter.unusedVariables false

namespace ZoneBank

open LifeSet Device LGate SGate ZoneData ZoneModule ZoneStage Regions OddTree.Geo Loop

attribute [consts] ZoneCore.tb_lo

/-- A strip condition, in the strip's far edge `σL` (`G₀_σL`) and the table's `lo`. -/
lemma farStrip_iff (b : BoundingBox) : FarStrip G₀ b ↔
    (35 ≤ b.yMin - b.xMax ∨ b.yMax - b.xMin ≤ -40 ∨ b.xMax + b.yMax + 6 ≤ 2 * G₀.σL - 14 ∨
      ((18 ≤ b.yMin - b.xMax ∨ b.yMax - b.xMin ≤ -19) ∧
        b.xMax + b.yMax + 6 ≤ RegisterTable.table.lo) ∨
      b.xMax + 26 ≤ G₀.σL ∨ b.yMax + 28 ≤ G₀.σL) := Iff.rfl

lemma farRest_iff (b : BoundingBox) : FarRest G₀ b ↔
    (FarStrip G₀ b ∨ (b.xMax ≤ 0 ∧ BoxSep b ⟨-4, 1, -4, 1⟩)) := Iff.rfl

attribute [layout] FarP FarT farRest_iff farStrip_iff HT HP FH PB zoneBoxes moved Prod.fst_neg
  Prod.snd_neg neg_neg Prod.neg_mk

variable (G : TokenReturn.Geo)

/-- Where zone `z` sits. -/
@[layout] def dz (z : Fin 3) : ℤ × ℤ :=
  (Frame.zoneRow + Frame.zonePitch * ((z : ℕ) : ℤ), G.xo + G.Lg + Frame.zoneReach)

/-- Zone `z`, in place. -/
noncomputable def Zz (z : Fin 3) : SGate 15 1 := Z (dz G z)

/-- **Zones are far apart.** -/
lemma zz_far (a b : Fin 3) (h : a < b) : FarSets (Zz G a).procs (Zz G b).procs := by
  have hab : (a : ℕ) < b := h; have := b.isLt
  refine (zones_far (dz G b) (dz G a) ?_ ?_ ?_ ?_).symm <;> layout_close

def tm (z : Fin 3) : Piece :=
  Piece.ray ⟨.north, (Bz z - G.Lg, G.xt z), 0⟩ (Frame.zoneTick / 4)
    (by
      simp only [consts]
      decide)
    ⟨Frame.zoneTick / 60, by simp only [consts]⟩

attribute [layout] tm

/-- The middle rays run north side by side, each `900` columns west of the one before:
    placement by spacing (`BoxesSep.of_chain`), one consecutive gap. -/
lemma tm_sep : ∀ a b : Fin 3, a < b → BoxesSep (tm G a).P (tm G b).P :=
  BoxesSep.of_chain (fun b => (-b.yMax, -b.yMin)) (fun a b h => by dsimp only at h; unfold BoxSep; omega) _
    (fun z => -G.xt z - 20) (fun z => -G.xt z + 20)
    (fun z b hb => by
      simp only [tm, Piece.ray_P, List.mem_singleton] at hb; subst hb; layout_close)
    (fun z => by dsimp only; omega) (fun i j h => by dsimp only; layout_close)

/-- The middle rays side by side. -/
def tmBus : {g : LGate 3 3 // IsBus (fun z => (tm G z).g) (fun z => (tm G z).T) (fun z => (tm G z).P)
    Frame.zoneTick g} :=
  lanes 3 (fun z => (tm G z).g) (fun z => (tm G z).T) (fun z => (tm G z).P) Frame.zoneTick
    (fun z => rfl) (fun z => (tm G z).hfn) (fun z => (tm G z).hper)
    (fun z => ⟨fun b hb => by simp [tm, Piece.ray, LGate.rayL] at hb, (tm G z).hP⟩) (fun z => (tm G z).hT) (tm_sep G)

noncomputable def tmS : SGate 3 3 :=
  SGate.ofLGate (tmBus G).1 ((tmBus G).2.period) (by rw [(tmBus G).2.latency]; decide)

/-- The middle rays' work. -/
@[layout] def tmE : List BoundingBox := (tm G 0).P ++ (tm G 1).P ++ (tm G 2).P

lemma tmS_procs : (tmS G).procs ⊆ boxSet (tmE G) := by
  refine Regions.boxSet_mono ((tmBus G).2.coveredP.trans ?_)
  intro b hb
  refine ⟨b, ?_, by simp [BoundingBox.Sub]⟩
  simpa [tmE, List.finRange, List.flatMap] using hb

lemma tmS_tight : (tmS G).tight = ∅ := by
  ext p
  simp only [tmS, SGate.ofLGate, Set.mem_empty_iff_false, iff_false]
  rintro ⟨b, hb, -⟩
  obtain ⟨z, e, he, -⟩ := (tmBus G).2.tightT b hb
  simp [tm] at he

lemma tm_far_zones (z : Fin 3) : FarSets (boxSet (tmE G)) (Zz G z).procs := by
  apply farP_shift; layout_close

lemma Zz_T (z : Fin 3) : (Zz G z).T = Frame.zoneTick := by
  show ZoneModule.zone.T = _
  unfold ZoneModule.zone ZoneStage.zone
  rw [SGate.seq_T, SGate.ofLGate_T, feed_spec.latency]
  rfl

noncomputable def Z01 : SGate 30 2 :=
  SGate.par (Zz G 0) (Zz G 1) (by rw [Zz_T, Zz_T]) (zz_far G 0 1 (by decide))
    (Z_tight_procs _) (Z_tight_procs _)

noncomputable def Z012 : SGate 45 3 :=
  SGate.par (Z01 G) (Zz G 2) (by show (Zz G 0).T = _; rw [Zz_T, Zz_T])
    ((zz_far G 0 2 (by decide)).union_left (zz_far G 1 2 (by decide)))
    (Set.union_subset_union (Z_tight_procs _) (Z_tight_procs _)) (Z_tight_procs _)

lemma Z012_procs : (Z012 G).procs = (Zz G 0).procs ∪ (Zz G 1).procs ∪ (Zz G 2).procs := rfl

/-- **The middle stage**: the three zones and the middle rays. -/
noncomputable def mid : SGate 48 6 :=
  SGate.par (Z012 G) (tmS G) (by show (Zz G 0).T = _; rw [Zz_T]; rfl)
    (by
      rw [Z012_procs]
      refine FarSets.union_left (FarSets.union_left ?_ ?_) ?_ <;>
      exact ((tm_far_zones G _).symm).mono le_rfl (tmS_procs G))
    (by
      rw [Z012_procs]
      exact Set.union_subset_union (Set.union_subset_union (Z_tight_procs _) (Z_tight_procs _))
        (Z_tight_procs _))
    (by rw [tmS_tight G]; exact Set.empty_subset _)

end ZoneBank
