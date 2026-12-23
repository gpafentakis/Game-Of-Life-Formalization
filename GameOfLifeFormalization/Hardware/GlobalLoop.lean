import GameOfLifeFormalization.Hardware.ControlStage

noncomputable section

/-!
# The global loop

`g = ControlStage ;; PathStage`: the controller and token trees, then the zone path beside the
looped lanes, with `g.out = g.inp` (`loop_closes`, `stage_meet`). Across the stages only bodies need
clearance from the other stage's work, so each side is given by exact tiles (`B1`, `fanT`, `retT`,
`loopT`) and coarse work (`W1`, `fanHull`, `retHull`, `tmE`, `loopHull`, the zone hulls).
-/

set_option linter.unusedVariables false

namespace GlobalLoop

open LifeSet Device LGate SGate ZoneModule ZoneStage Regions OddTree.Geo Loop ZoneBank ZonePath PathStage ControlStage

variable (G : ControlStage.Geo)

/-- The first stage's work. -/
def W1 : List BoundingBox := [FP G] ++ treesC G
/-- The first stage's bodies. -/
def B1 : List BoundingBox := [FT G] ++ treesT G
/-- The looped lanes' tiles. -/
noncomputable def loopT : List BoundingBox :=
  (List.finRange G.w).flatMap (fun i => ((loopGeo G.toS2).lane i).T)

lemma S2_tight_sub : (PathStage.stage G.toS2).tight ⊆
    boxSet (fanT (tg G)) ∪ (mid (tg G)).tight ∪ boxSet (retT (tg G)) ∪ boxSet (loopT G) := by
  have hf := fan_tight (tg G); have hr := ret_tight (tg G); have hl := Regions.boxSet_mono (loopGeo G.toS2).bus.2.coveredT
  rintro p (((hp | hp) | hp) | hp)
  exacts [Or.inl (Or.inl (Or.inl (hf hp))), Or.inl (Or.inl (Or.inr hp)), Or.inl (Or.inr (hr hp)),
    Or.inr (hl hp)]

lemma S2_procs_sub : (PathStage.stage G.toS2).procs ⊆
    (boxSet (fanHull (tg G)) ∪ boxSet (fanT (tg G)) ∪ boxSet (retT (tg G)) ∪
      boxSet (retHull (tg G)) ∪ boxSet (tmE (tg G)) ∪
      ((mid (tg G)).tight ∪ ((Zz (tg G) 0).procs ∪ (Zz (tg G) 1).procs ∪ (Zz (tg G) 2).procs))) ∪
    boxSet (loopHull G.toS2) := by
  rintro p (hp | hp)
  exacts [Or.inl (zonePath_procs_sub G.toS2 hp), Or.inr hp]

lemma S2_tight_procs : (PathStage.stage G.toS2).tight ⊆ (PathStage.stage G.toS2).procs := by
  rintro p (hp | hp)
  exacts [Or.inl (zonePath_tight_procs G.toS2 hp), Or.inr (loopS_tight G.toS2 hp)]

lemma forall3 {P : BoundingBox → Prop} {x : BoundingBox} {f : Fin 3 → List BoundingBox}
    (h0 : ∀ b ∈ [x], P b) (h : ∀ c, ∀ b ∈ f c, P b) : ∀ b ∈ [x] ++ (f 0 ++ f 1 ++ f 2), P b :=
  fun b hb => (List.mem_append.1 hb).elim (h0 b) (forall_fin3 h b)

lemma sepW1 {Y : List BoundingBox} (h0 : BoxesSep [FP G] Y)
    (h : ∀ c, BoxesSep (OddTree.coarse (tg G) c) Y) : BoxesSep (W1 G) Y := forall3 h0 h
lemma sepB1 {Y : List BoundingBox} (h0 : BoxesSep [FT G] Y)
    (h : ∀ c, BoxesSep (OddTree.treeT (tg G) c) Y) : BoxesSep (B1 G) Y := forall3 h0 h

lemma sep_fanT_r {X : List BoundingBox} (h : ∀ a, BoxesSep X (Fan.Geo.kT (tg G) a)) :
    BoxesSep X (fanT (tg G)) := fun x hx y hy =>
  forall_fanT (tg G) (fun a y hy => h a x hx y hy) y hy

lemma sep_loopT {X : List BoundingBox} (h : ∀ i, BoxesSep X ((loopGeo G.toS2).lane i).T) :
    BoxesSep X (loopT G) := fun x hx y hy =>
  let ⟨i, _, hy⟩ := List.mem_flatMap.mp hy; h i x hx y hy

lemma sep_loopHull {X : List BoundingBox} (h : ∀ i, BoxesSep X ((loopGeo G.toS2).coarse i)) :
    BoxesSep X (loopHull G.toS2) := fun x hx y hy =>
  let ⟨i, _, hy⟩ := List.mem_flatMap.mp hy; h i x hx y hy

attribute [layout] LGate.Piece.unitT LGate.Piece.translate_T

lemma procs_far_tight : FarSets (ControlStage.stage G).procs (PathStage.stage G.toS2).tight := by
  refine FarSets.mono ?_ (Regions.boxSet_mono (Covered.append (Fp_procs G).left (T012_procs G).right))
    (S2_tight_sub G)
  refine FarSets.union_right (FarSets.union_right (FarSets.union_right ?_ ?_) ?_) ?_
  · exact farSets_boxes (sepW1 G (sep_fanT_r G fun a => by layout_close)
      fun c => sep_fanT_r G fun a => by layout_close)
  · exact far_mid_tight (tg G) fun z => forall3 (f := OddTree.coarse (tg G)) (by layout_close) fun c => by layout_close
  · exact farSets_boxes (sepW1 G (sep_retT (tg G) (fun a => by layout_close) (fun a => by layout_close))
      fun c => sep_retT (tg G) (fun a => by layout_close) (fun a => by layout_close))
  · exact farSets_boxes (sepW1 G (sep_loopT G fun i => by
        refine Polyline.sep_of_cov ((loopGeo G.toS2).lane_T_tiles i) ?_
        simp only [PathStage.loopGeo, kitG_P_int]
        layout_close)
      fun c => sep_loopT G fun i => by
        refine Polyline.sep_of_cov ((loopGeo G.toS2).lane_T_tiles i) ?_
        simp only [PathStage.loopGeo, kitG_P_int]
        layout_close)

lemma tight_far_procs : FarSets (ControlStage.stage G).tight (PathStage.stage G.toS2).procs := by
  refine FarSets.mono ?_ (Regions.boxSet_mono (Covered.append (Fp_tight G).left (T012_tight G).right))
    (S2_procs_sub G)
  have hP : ∀ z, ∀ b ∈ B1 G, FarP (b.translate (-(dz (tg G) z))) :=
    fun z => forall3 (f := OddTree.treeT (tg G)) (by layout_close) fun c => by layout_close
  refine FarSets.union_right (FarSets.union_right (FarSets.union_right (FarSets.union_right
    (FarSets.union_right (FarSets.union_right ?_ ?_) ?_) ?_) ?_) (FarSets.union_right ?_ ?_)) ?_
  · exact farSets_boxes (sepB1 G (by layout_close) fun c => by layout_close)
  · exact farSets_boxes (sepB1 G (sep_fanT_r G fun a => by layout_close)
      fun c => sep_fanT_r G fun a => by layout_close)
  · exact farSets_boxes (sepB1 G (sep_retT (tg G) (fun a => by layout_close) (fun a => by layout_close))
      fun c => sep_retT (tg G) (fun a => by layout_close) (fun a => by layout_close))
  · exact farSets_boxes (sepB1 G (sep_retHull (tg G) (fun a => by layout_close) (fun a => by layout_close))
      fun c => sep_retHull (tg G) (fun a => by layout_close) (fun a => by layout_close))
  · exact farSets_boxes (sepB1 G (by layout_close) fun c => by layout_close)
  · exact far_mid_tight (tg G) (fun z b hb => farT_of_farP (hP z b hb))
  · exact ((farP_shift (hP 0)).union_right (farP_shift (hP 1))).union_right (farP_shift (hP 2))
  · exact farSets_boxes (sepB1 G (sep_loopHull G fun i => by layout_close)
      fun c => sep_loopHull G fun i => by layout_close)

lemma tight_far_tight : FarSets (ControlStage.stage G).tight (PathStage.stage G.toS2).tight :=
  (tight_far_procs G).mono le_rfl (S2_tight_procs G)

/-- **The first stage's kept outputs are the second stage's inputs.** -/
lemma stage_meet : (ControlStage.stage G).out = (PathStage.stage G.toS2).inp := by
  funext i
  rw [ControlStage.stage_out, S2_inp, Fin.append_val]
  have hi := i.isLt
  by_cases h : (i : ℕ) < 48
  · rw [dif_pos h]
    show _ = (Fan.bus (tg G)).1.inp _
    rw [(Fan.bus (tg G)).2.inp]
    unfold Fan.lane
    by_cases h45 : (i : ℕ) < 45
    · rw [dif_pos h45]
      by_cases h14 : (i : ℕ) % 15 < 14
      · rw [if_pos h14, κ_gated G i h45 h14, Fpar_out_F, Fp_out]
        simp only [Fan.gated, Piece.ray_inp, Fan.Geo.base]
      · erw [if_neg h14, κ_tok G i h45 h14, Fpar_out_T, OddTree.tree_out, (Fan.tokSpec _ _).inp]
        rfl
    · rw [dif_neg h45, κ_ret G i (by omega) h, Fpar_out_T, OddTree.tree_out]
      rfl
  · rw [dif_neg h, loopS_inp, κ_loop G i (by omega), Fpar_out_F, Fp_out]
    simp only [Loop.Geo.ρ, loopGeo, Port.mk.injEq, Prod.mk.injEq, true_and, and_true]
    push_cast
    ring

/-- **The second stage's outputs are the first stage's inputs.** -/
lemma stage_return : (PathStage.stage G.toS2).out = (ControlStage.stage G).inp := by
  funext k
  rw [S2_out, ControlStage.stage_inp, Fin.append_val]
  have hk := k.isLt
  by_cases h : (k : ℕ) < 6
  · rw [dif_pos h]
    show (ReturnBus.bus (tg G)).1.out _ = _
    rw [(ReturnBus.bus (tg G)).2.out]
    unfold ReturnBus.lane
    by_cases h3 : (k : ℕ) < 3
    · erw [dif_pos h3, (Answer.Geo.laneSpec _ _).out, ι_lo G k h3, Fpar_inp_F, Fp_inp]
      layout_close [Answer.Geo.ρ]
    · erw [dif_neg h3, (TokenReturn.Geo.laneSpec _ _).out, ι_mid G k (by omega) h, Fpar_inp_T, OddTree.tree_inp]
  · rw [dif_neg h, loopS_out, ι_hi G k (by omega), Fpar_inp_F, Fp_inp]
    simp only [Loop.Geo.ρ, loopGeo, Port.mk.injEq, Prod.mk.injEq, true_and, and_true]
    push_cast
    ring

/-- **The global loop**: the controller and the trees, then the zones and the looped lanes. -/
noncomputable def g : SGate (6 + G.w) (6 + G.w) :=
  SGate.seq (ControlStage.stage G) (PathStage.stage G.toS2) (stage_meet G) (procs_far_tight G) (tight_far_procs G) (tight_far_tight G)

/-- **The loop closes.** -/
lemma loop_closes : (g G).out = (g G).inp := stage_return G

end GlobalLoop
