import GameOfLifeFormalization.Hardware.ZonePath

noncomputable section

/-!
# The second stage: zone path beside the looped lanes

`PathStage = zonePath ‖ loopS`. The looped lanes start on lane `lp0 = 245`, below the zone path, and
are as long as its tick `zoneTick + retLatency + 2 xo + 4 Lg` through their west run `Xs = xsBase +
Lg − (nest / 4) (w − 1)` (`Lg` linear in `w`, `Geo.room`). `withProcs` widens the work region to the
lanes' coarse boxes.
-/

set_option linter.unusedVariables false

namespace PathStage

open LifeSet Device LGate SGate ZoneModule ZoneStage Regions OddTree.Geo Loop ZoneBank ZonePath

/-- A stage with a larger work region. -/
def withProcs {n m : ℕ} (A : SGate n m) (P : Set (ℤ × ℤ)) (h : A.procs ⊆ P) : SGate n m :=
  { A with procs := P, run_in := fun s x hx k hk => (A.run_in s x hx k hk).trans h }

/-- The looped lanes' entry and return rays (`Loop.Geo.E₀`, `R₀`). -/
@[consts] def loopE₀ : ℕ := 60
@[consts] def loopR₀ : ℕ := 179
/-- The outer lane's skew: the least multiple of 120 a skewer takes (`LaneUnit.minSkew`). -/
@[consts] def loopσ : ℕ := 120 * ((LaneUnit.minSkew + 119) / 120)
/-- The west run for `Lg = 0` and one lane: a looped lane takes `2 fixedCells + 4 cornerExtra +
    4 E₀ + 4 R₀ + 2 xo + 4 Xs + σ₀ + nest (w − 1)` (`Loop.Geo.L`), which must be the zone path's tick
    `zoneTick + retLatency + 2 xo + 4 Lg`; each further lane's extra skew `nest` is paid by
    `nest / 4` fewer columns. -/
@[consts] def xsBase : ℕ :=
  (Frame.zoneTick + Answer.retLatency -
    (2 * fixedCells + 4 * cornerExtra + 4 * loopE₀ + 4 * loopR₀) - loopσ) / 4

/-- The global parameters: the zone path's, and the number of looped lanes. `room` is
    `Loop.Geo.room` for this west run. -/
structure Geo extends TokenReturn.Geo where
  w : ℕ
  hw : 1 ≤ w
  room : (2 * nest + 3 * (nest / 4)) * (w - 1) + 2 * loopσ + 180 ≤ 3 * xsBase + 3 * Lg

variable (G : Geo)

/-- The looped lanes' geometry. -/
def loopGeo : Loop.Geo where
  xo := G.xo
  r₀ := (kitG.P : ℤ) * 245
  w := G.w
  E₀ := loopE₀
  R₀ := loopR₀
  Xs := xsBase + G.Lg - nest / 4 * (G.w - 1)
  σ₀ := loopσ
  hxo := G.hxo
  hE₀ := by decide
  hE₀' := by decide
  hR₀ := by decide
  hR₀' := by decide
  hXs := by
    have := G.room; obtain ⟨t, ht⟩ := G.hLg
    exact Nat.dvd_of_mod_eq_zero (by (simp only [consts] at *; omega))
  hσ := by decide
  hσ' := by decide
  room := by have := G.room; (simp only [consts] at *; omega)

lemma loop_L : (loopGeo G).L = Frame.zoneTick + Answer.retLatency + 2 * G.xo + 4 * G.Lg := by
  simp only [Loop.Geo.L, loopGeo]
  layout_close

/-- The looped lanes' work. -/
def loopHull : List BoundingBox := (List.finRange G.w).flatMap (loopGeo G).coarse

/-- **The looped lanes** as a stage. -/
noncomputable def loopS : SGate G.w G.w :=
  withProcs (SGate.ofLGate (loopGeo G).bus.1 (loopGeo G).bus.2.period (by
    rw [(loopGeo G).bus.2.latency, loop_L]
    obtain ⟨t, ht⟩ := G.hLg; obtain ⟨u, hu⟩ := G.hxo
    exact ⟨(Frame.zoneTick + Answer.retLatency) / 60 + u + 2 * t, by (simp only [consts] at *; omega)⟩))
    (boxSet (loopHull G)) (Regions.boxSet_mono (loopGeo G).bus.2.coveredP)

lemma loopS_T : (loopS G).T = Frame.zoneTick + Answer.retLatency + 2 * G.xo + 4 * G.Lg := by
  show (loopGeo G).bus.1.latency = _
  rw [(loopGeo G).bus.2.latency, loop_L]

lemma loopS_procs : (loopS G).procs = boxSet (loopHull G) := rfl

lemma loopS_tight : (loopS G).tight ⊆ boxSet (loopHull G) := by
  refine Regions.boxSet_mono fun b hb => ?_
  obtain ⟨i, e, he, hbe⟩ := (loopGeo G).bus.2.tight b hb
  exact ⟨e, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, he⟩, hbe⟩

lemma loopS_inp (k : Fin G.w) : (loopS G).inp k = ⟨.east, ((loopGeo G).ρ k, G.xo), 2⟩ := by
  change (loopGeo G).bus.1.inp k = _; erw [(loopGeo G).bus.2.inp, ((loopGeo G).laneSpec k).inp]; rfl

lemma loopS_out (k : Fin G.w) : (loopS G).out k = ⟨.east, ((loopGeo G).ρ k, 0), 2⟩ := by
  change (loopGeo G).bus.1.out k = _; erw [(loopGeo G).bus.2.out, ((loopGeo G).laneSpec k).out]

lemma zonePath_T : (zonePath G.toGeo).T = Frame.zoneTick + Answer.retLatency + 2 * G.xo + 4 * G.Lg := by
  have h₁ : (fanS G.toGeo).T = 2 * G.Lg := by
    unfold fanS; rw [SGate.ofLGate_T]; exact (Fan.bus G.toGeo).2.latency
  have h₂ : (mid G.toGeo).T = Frame.zoneTick := Zz_T G.toGeo 0
  have h₃ : (retS G.toGeo).T = ReturnBus.L G.toGeo := by
    unfold retS; rw [SGate.ofLGate_T]; exact (ReturnBus.bus G.toGeo).2.latency
  rw [zonePath, SGate.seq_T, FM, SGate.seq_T, h₁, h₂, h₃, ReturnBus.L]
  omega

/-- Everything the zone path covers, apart from the zones. -/
lemma zonePath_procs_sub : (zonePath G.toGeo).procs ⊆
    boxSet (fanHull G.toGeo) ∪ boxSet (fanT G.toGeo) ∪ boxSet (retT G.toGeo) ∪
      boxSet (retHull G.toGeo) ∪ boxSet (tmE G.toGeo) ∪
      ((mid G.toGeo).tight ∪ ((Zz G.toGeo 0).procs ∪ (Zz G.toGeo 1).procs ∪ (Zz G.toGeo 2).procs)) := by
  have hf := fan_procs G.toGeo; have ht := fan_tight G.toGeo
  have hr := ret_tight G.toGeo; have hp := ret_procs G.toGeo
  have hm := tmS_procs G.toGeo
  rw [zonePath_procs, FM_procs, FM_tight, mid_procs]
  intro p hp'
  have := @hf p; have := @ht p; have := @hr p; have := @hp p; have := @hm p
  simp only [Set.mem_union] at hp' ⊢
  rcases hp' with (((h | h) | (h | (((h | h) | h) | h))) | h) | ((h | h) | h) <;> simp_all

attribute [layout] Loop.Geo.coarse Loop.Geo.ρ Loop.Geo.e Loop.Geo.Rr Loop.Geo.Wc Loop.Geo.j loopGeo

lemma forall_loopHull {P : BoundingBox → Prop} (h : ∀ i, ∀ b ∈ (loopGeo G).coarse i, P b) :
    ∀ b ∈ loopHull G, P b := fun b hb =>
  let ⟨i, _, hb⟩ := List.mem_flatMap.mp hb; h i b hb

lemma sep_loop {Y : List BoundingBox} (h : ∀ i, BoxesSep ((loopGeo G).coarse i) Y) :
    FarSets (boxSet Y) (boxSet (loopHull G)) :=
  (farSets_boxes (forall_loopHull G (fun i x hx => h i x hx))).symm

lemma zonePath_far_loop : FarSets (zonePath G.toGeo).procs (loopS G).procs := by
  rw [loopS_procs]
  refine FarSets.mono ?_ (zonePath_procs_sub G) le_rfl
  have hL : ∀ i z, ∀ b ∈ (loopGeo G).coarse i, FarP (b.translate (-(dz G.toGeo z))) :=
    fun i z => by layout_close
  have hP : ∀ b ∈ loopHull G, ∀ z, FarP (b.translate (-(dz G.toGeo z))) :=
    forall_loopHull G fun i b hb z => hL i z b hb
  have hT : ∀ b ∈ loopHull G, ∀ z, FarT (b.translate (-(dz G.toGeo z))) :=
    fun b hb z => farT_of_farP (hP b hb z)
  refine FarSets.union_left (FarSets.union_left (FarSets.union_left (FarSets.union_left
    (FarSets.union_left ?_ ?_) ?_) ?_) ?_) (FarSets.union_left ?_ ?_)
  · exact sep_loop G fun i => by layout_close
  · exact sep_loop G fun i => BoxesSep.symm (sep_fanT G.toGeo fun a => BoxesSep.symm (by layout_close))
  · exact sep_loop G fun i => sep_retT G.toGeo
      (fun a => by simp only [layout]; layout_close)
      (fun a => by layout_close)
  · exact sep_loop G fun i => sep_retHull G.toGeo (fun a => by layout_close) (fun a => by layout_close)
  · exact sep_loop G fun i => by layout_close
  · exact (far_mid_tight G.toGeo (fun z b hb => hT b hb z)).symm
  · exact ((((farP_shift (fun b hb => hP b hb 0)).union_right
      (farP_shift (fun b hb => hP b hb 1))).union_right (farP_shift (fun b hb => hP b hb 2)))).symm

lemma zonePath_tight_procs : (zonePath G.toGeo).tight ⊆ (zonePath G.toGeo).procs := by
  rw [zonePath_procs]
  rintro p (hp | hp)
  exacts [Or.inl (Or.inl (FM_tight_procs G.toGeo hp)), Or.inl (Or.inr hp)]

/-- **The second stage**: the zone path beside the looped lanes. -/
noncomputable def stage : SGate (48 + G.w) (6 + G.w) :=
  SGate.par (zonePath G.toGeo) (loopS G) (by rw [zonePath_T, loopS_T])
    (zonePath_far_loop G) (zonePath_tight_procs G)
    ((loopS_tight G).trans (by rw [loopS_procs]))

lemma S2_inp : (stage G).inp = Fin.append (zonePath G.toGeo).inp (loopS G).inp := rfl
lemma S2_out : (stage G).out = Fin.append (zonePath G.toGeo).out (loopS G).out := rfl

end PathStage
