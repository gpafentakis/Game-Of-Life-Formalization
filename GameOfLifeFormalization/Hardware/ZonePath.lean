import GameOfLifeFormalization.Hardware.Fan
import GameOfLifeFormalization.Hardware.ReturnBus
import GameOfLifeFormalization.Hardware.ZoneBank

noncomputable section

/-!
# The zone path: fan, zones, returns

`zonePath = (fan ;; mid) ;; ret`: the fan carries 42 gated outputs, 3 tokens and 3 returns to the
zones, the zones answer at lag 2, the ret stage carries answers and returns back. This file proves
the ports meet (`fan_meets_mid`, `mid_meets_ret`) and the stages keep apart, each stage given by
coarse boxes and exact bodies (`fanHull`, `fanT`, `retT`, `retHull`), a zone by its hulls
(`Regions`).
-/

set_option linter.unusedVariables false

namespace ZonePath

open LifeSet Device LGate SGate ZoneData ZoneModule ZoneStage Regions OddTree.Geo Loop ZoneBank

/-- **The zone's inputs**: gated input `j` on row `P gm j + gatedRow` at the zone's west edge,
    the token on its row, three columns further west. -/
lemma inPort_eq : ∀ j : Fin 15, inPort j = if (j : ℕ) < 14
    then ⟨.east, (kitG.P * (Fan.gm j : ℤ) + Frame.gatedRow, -Frame.zoneReach), 2⟩
    else ⟨.east, (ZoneData.tokRow, -Frame.zoneReach - 3), 2⟩ := by
  decide +kernel

variable (G : TokenReturn.Geo)

lemma Zz_inp (z : Fin 3) (j : Fin 15) : (Zz G z).inp j = (inPort j).translate (dz G z) := by
  show (feed.inp j).translate _ = _
  rw [feed_spec.inp]


lemma mid_inp (i : Fin 48) : (mid G).inp i =
    if h : (i : ℕ) < 45 then
      (inPort ⟨(i : ℕ) % 15, Nat.mod_lt _ (by norm_num)⟩).translate (dz G ⟨(i : ℕ) / 15, by omega⟩)
    else (tm G ⟨(i : ℕ) - 45, by omega⟩).g.inp 0 := by
  show Fin.append (Fin.append (Fin.append (Zz G 0).inp (Zz G 1).inp) (Zz G 2).inp)
    (tmBus G).1.inp i = _
  simp only [Fin.append_val, Zz_inp, (tmBus G).2.inp]
  split_ifs <;> first | omega | rfl | (congr 2 <;> ext <;> simp <;> omega)

lemma mid_out (i : Fin 6) : (mid G).out i =
    if h : (i : ℕ) < 3 then (G₀.out 0).translate (dz G ⟨i, h⟩)
    else (tm G ⟨(i : ℕ) - 3, by omega⟩).g.out 0 := by
  show Fin.append (Fin.append (Fin.append (Zz G 0).out (Zz G 1).out) (Zz G 2).out)
    (tmBus G).1.out i = _
  simp only [Fin.append_val, Fin.fin_one_eq_zero, (tmBus G).2.out,
    show ∀ z, (Zz G z).out 0 = (G₀.out 0).translate (dz G z) from fun _ => rfl]
  split_ifs <;> first | omega | (congr 2 <;> ext <;> simp <;> omega)

/-- **The fan.** -/
noncomputable def fanS : SGate 48 48 :=
  SGate.ofLGate (Fan.bus G).1 (Fan.bus G).2.period (by
    rw [(Fan.bus G).2.latency]; obtain ⟨t, ht⟩ := G.hLg; exact ⟨t, by (simp only [consts] at *; omega)⟩)

/-- **The ret stage.** -/
noncomputable def retS : SGate 6 6 :=
  SGate.ofLGate (ReturnBus.bus G).1 (ReturnBus.bus G).2.period (by
    rw [(ReturnBus.bus G).2.latency, ReturnBus.L]
    obtain ⟨t, ht⟩ := G.hLg; obtain ⟨u, hu⟩ := G.hxo; exact ⟨Answer.retLatency / 60 + u + t, by (simp only [consts] at *; omega)⟩)


/-- **The fan meets the zones.** -/
lemma fan_meets_mid : (fanS G).out = (mid G).inp := by
  funext i
  rw [mid_inp, show (fanS G).out i = _ from (Fan.bus G).2.out i]
  unfold Fan.lane
  by_cases h : (i : ℕ) < 45
  · rw [dif_pos h, dif_pos h, inPort_eq]
    by_cases h' : (i : ℕ) % 15 < 14
    · rw [if_pos h', if_pos h']
      layout_close [Fan.gated, Piece.ray_out, dz, Fan.Geo.base, Fan.gm]
    · erw [if_neg h', if_neg h', (Fan.tokSpec _ _).out]
      layout_close [dz, Fan.Geo.tau]
  · rw [dif_neg h, dif_neg h]
    layout_close [Fan.tret, tm, Piece.ray_out, Piece.ray_inp]

/-- **The zones meet the ret stage.** -/
lemma mid_meets_ret : (mid G).out = (retS G).inp := by
  funext i
  rw [mid_out, show (retS G).inp i = _ from (ReturnBus.bus G).2.inp i]
  unfold ReturnBus.lane
  by_cases h : (i : ℕ) < 3
  · erw [dif_pos h, dif_pos h, ((ReturnBus.A G).laneSpec _).inp,
      (by decide +kernel : G₀.out 0 = ⟨.east, (Frame.zoneOutRow, Frame.zoneOutCol), 2⟩)]
    layout_close [dz, Answer.Geo.orow, Answer.Geo.ocol, ReturnBus.A]
  · erw [dif_neg h, dif_neg h, (TokenReturn.Geo.laneSpec _ _).inp]
    layout_close [tm, Piece.ray_out, Bz, TokenReturn.Geo.T0]

/-- Zone `z`'s gated rays. -/
def GR (z : Fin 3) : BoundingBox :=
  ⟨Frame.zoneRow + Frame.gatedRow - 1 + Frame.zonePitch * ((z : ℕ) : ℤ),
    Frame.zoneRow + 276 + Frame.zonePitch * ((z : ℕ) : ℤ), G.xo, G.xo + G.Lg + 11⟩

/-- The fan's work, coarsely: the gated rays of each zone, the tokens' and the token returns'
    own envelopes (the trees of the first stage pass between them). -/
def fanHull : List BoundingBox :=
  [GR G 0, GR G 1, GR G 2] ++ Fan.tokE G 0 ++ Fan.tokE G 1 ++ Fan.tokE G 2 ++
    (Fan.tret G 0).P ++ (Fan.tret G 1).P ++ (Fan.tret G 2).P
/-- The fan's bodies: the tokens' turns. -/
def fanT : List BoundingBox := Fan.Geo.kT G 0 ++ Fan.Geo.kT G 1 ++ Fan.Geo.kT G 2

lemma GR_mem (z : Fin 3) : GR G z ∈ fanHull G := by unfold fanHull; fin_cases z <;> simp

lemma tokE_sub (z : Fin 3) : Fan.tokE G z ⊆ fanHull G := by
  intro b hb; fin_cases z <;> simp at hb <;> simp [fanHull, hb]

lemma tret_sub (z : Fin 3) : (Fan.tret G z).P ⊆ fanHull G := by
  intro b hb; fin_cases z <;> simp at hb <;> simp [fanHull, hb]

lemma kT_sub (z : Fin 3) : Fan.Geo.kT G z ⊆ fanT G := by
  intro b hb; fin_cases z <;> simp at hb <;> simp [fanT, hb]

lemma sub_refl (b : BoundingBox) : b.Sub b := by unfold BoundingBox.Sub; omega

lemma fan_E_cov (i : Fin 48) : Covered (Fan.E G i) (fanHull G) := by
  have := G.hLg; have := G.hxo; have := G.hLg'; have hi := i.isLt
  intro b hb
  unfold Fan.E at hb
  by_cases h : (i : ℕ) < 45
  · rw [dif_pos h] at hb
    by_cases h' : (i : ℕ) % 15 < 14
    · rw [if_pos h'] at hb
      refine ⟨GR G ⟨(i : ℕ) / 15, by omega⟩, GR_mem G _, ?_⟩
      simp only [Fan.gated, Piece.ray_P, List.mem_singleton] at hb
      subst hb
      layout_close [GR, BoundingBox.Sub, Fan.Geo.base, Fan.gm]
    · rw [if_neg h'] at hb
      exact ⟨b, tokE_sub G _ hb, sub_refl b⟩
  · rw [dif_neg h] at hb
    exact ⟨b, tret_sub G _ hb, sub_refl b⟩

lemma fan_procs : (fanS G).procs ⊆ boxSet (fanHull G) := by
  refine Regions.boxSet_mono ((Fan.bus G).2.coveredP.trans ?_)
  intro b hb
  obtain ⟨i, -, hb⟩ := List.mem_flatMap.mp hb
  exact fan_E_cov G i b hb

lemma fan_tight : (fanS G).tight ⊆ boxSet (fanT G) := by
  refine Regions.boxSet_mono ((Fan.bus G).2.coveredT.trans ?_)
  intro b hb
  obtain ⟨i, -, hb⟩ := List.mem_flatMap.mp hb
  unfold Fan.lane at hb
  split_ifs at hb with h h'
  · simp [Fan.gated, Piece.ray_T] at hb
  · obtain ⟨e, he, hs⟩ := Fan.tok_T G _ b hb
    exact ⟨e, kT_sub G _ he, hs⟩
  · simp [Fan.tret, Piece.ray_T] at hb

/-- The ret stage's bodies: the answers' and the tails' turns. -/
def retT : List BoundingBox :=
  ((ReturnBus.A G).lane 0).T ++ ((ReturnBus.A G).lane 1).T ++ ((ReturnBus.A G).lane 2).T ++
    (G.lane 0).T ++ (G.lane 1).T ++ (G.lane 2).T

/-- The ret stage's work, coarsely. -/
def retHull : List BoundingBox :=
  (ReturnBus.A G).coarse 0 ++ (ReturnBus.A G).coarse 1 ++ (ReturnBus.A G).coarse 2 ++
    G.coarse 0 ++ G.coarse 1 ++ G.coarse 2

lemma ret_tight : (retS G).tight ⊆ boxSet (retT G) := by
  refine Regions.boxSet_mono ((ReturnBus.bus G).2.coveredT.trans ?_)
  intro b hb
  obtain ⟨i, -, hb⟩ := List.mem_flatMap.mp hb
  exact ⟨b, by fin_cases i <;> simp [ReturnBus.lane] at hb <;> simp [retT, hb], sub_refl b⟩

lemma ret_procs : (retS G).procs ⊆ boxSet (retHull G) := by
  refine Regions.boxSet_mono ((ReturnBus.bus G).2.coveredP.trans ?_)
  intro b hb
  obtain ⟨i, -, hb⟩ := List.mem_flatMap.mp hb
  exact ⟨b, by fin_cases i <;> simp [ReturnBus.E] at hb <;> simp [retHull, hb], sub_refl b⟩

lemma farT_of_farP {b : BoundingBox} (h : FarP b) : FarT b :=
  ⟨BoxSep.of_sub (sub_refl b) HT_sub h.1, Or.inl h.2.1⟩

attribute [layout] fanHull GR Fan.tokE Fan.tret TokenReturn.Geo.U TokenReturn.Geo.T0 dz Fan.Geo.kT Fan.Geo.tau
  TokenReturn.Geo.tiles TokenReturn.Geo.coarse Answer.Geo.coarse ReturnBus.A tmE LGate.Piece.turnA_T
  Fin.val_zero Fin.val_one Fin.val_two mul_one sub_zero Answer.Geo.orow Answer.Geo.ocol
  Answer.Geo.r₁ Answer.Geo.r₂ Answer.Geo.xv Answer.Geo.cs Answer.Geo.ρ

/-- A property of every box of three families. -/
lemma forall_fin3 {P : BoundingBox → Prop} {f : Fin 3 → List BoundingBox}
    (h : ∀ a, ∀ b ∈ f a, P b) : ∀ b ∈ f 0 ++ f 1 ++ f 2, P b := by
  simp only [List.forall_mem_append]; exact ⟨⟨h 0, h 1⟩, h 2⟩

/-- A property of every box of two triples of families. -/
lemma forall_fin3₂ {P : BoundingBox → Prop} {f g : Fin 3 → List BoundingBox}
    (h : ∀ a, ∀ b ∈ f a, P b) (h' : ∀ a, ∀ b ∈ g a, P b) :
    ∀ b ∈ f 0 ++ f 1 ++ f 2 ++ g 0 ++ g 1 ++ g 2, P b := by
  simp only [List.forall_mem_append]; exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h' 0⟩, h' 1⟩, h' 2⟩

lemma forall_fanT {P : BoundingBox → Prop} (h : ∀ a, ∀ b ∈ Fan.Geo.kT G a, P b) :
    ∀ b ∈ fanT G, P b := forall_fin3 h
lemma forall_retT {P : BoundingBox → Prop} (h : ∀ a, ∀ b ∈ ((ReturnBus.A G).lane a).T, P b)
    (h' : ∀ a, ∀ b ∈ (G.lane a).T, P b) : ∀ b ∈ retT G, P b := forall_fin3₂ h h'
lemma forall_retHull {P : BoundingBox → Prop} (h : ∀ a, ∀ b ∈ (ReturnBus.A G).coarse a, P b)
    (h' : ∀ a, ∀ b ∈ G.coarse a, P b) : ∀ b ∈ retHull G, P b := forall_fin3₂ h h'

/-- Clear of the ret stage's bodies: clear of every answer's and tail's tiles. -/
lemma sep_retT {X : List BoundingBox} (h : ∀ a, BoxesSep X ((ReturnBus.A G).tiles a))
    (h' : ∀ a, BoxesSep X (G.tiles a)) : BoxesSep X (retT G) := fun x hx =>
  forall_retT G (fun a y hy => Polyline.sep_of_cov ((ReturnBus.A G).lane_tiles a) (h a) x hx y hy)
    (fun a y hy => Polyline.sep_of_cov (G.lane_tiles a) (h' a) x hx y hy)

lemma sep_retHull {X : List BoundingBox} (h : ∀ a, BoxesSep X ((ReturnBus.A G).coarse a))
    (h' : ∀ a, BoxesSep X (G.coarse a)) : BoxesSep X (retHull G) := fun x hx =>
  forall_retHull G (fun a y hy => h a x hx y hy) (fun a y hy => h' a x hx y hy)

lemma sep_fanT {Y : List BoundingBox} (h : ∀ a, BoxesSep (Fan.Geo.kT G a) Y) :
    BoxesSep (fanT G) Y :=
  forall_fanT G (fun a x hx => h a x hx)

lemma mid_tight : (mid G).tight = (Zz G 0).tight ∪ (Zz G 1).tight ∪ (Zz G 2).tight ∪
    (tmS G).tight := rfl
lemma mid_procs : (mid G).procs = (Zz G 0).procs ∪ (Zz G 1).procs ∪ (Zz G 2).procs ∪
    (tmS G).procs := rfl

/-- Anything far from every zone's bodies (in each zone's frame) is far from `mid`'s bodies. -/
lemma far_mid_tight {X : List BoundingBox} (h : ∀ z, ∀ b ∈ X, FarT (b.translate (-(dz G z)))) :
    FarSets (boxSet X) (mid G).tight := by
  rw [mid_tight, tmS_tight]
  exact (((farT_shift (h 0)).union_right (farT_shift (h 1))).union_right
    (farT_shift (h 2))).union_right fun _ _ _ hq => hq.elim

/-- Anything far from every zone's work and from the middle rays is far from `mid`'s work. -/
lemma far_mid_procs {X : List BoundingBox} (h : ∀ z, ∀ b ∈ X, FarP (b.translate (-(dz G z))))
    (ht : BoxesSep X (tmE G)) : FarSets (boxSet X) (mid G).procs := by
  rw [mid_procs]
  exact (((farP_shift (h 0)).union_right (farP_shift (h 1))).union_right
    (farP_shift (h 2))).union_right ((farSets_boxes ht).mono le_rfl (tmS_procs G))

lemma fanT_farP (z : Fin 3) : ∀ b ∈ fanT G, FarP (b.translate (-(dz G z))) :=
  forall_fanT G fun a => by layout_close

/-- **Fan, then zones.** -/
noncomputable def FM : SGate 48 6 :=
  SGate.seq (fanS G) (mid G) (fan_meets_mid G)
    ((far_mid_tight G fun z => by layout_close).mono (fan_procs G) le_rfl)
    ((far_mid_procs G (fanT_farP G) (sep_fanT G fun a => by layout_close)).mono (fan_tight G) le_rfl)
    ((far_mid_tight G (fun z b hb => farT_of_farP (fanT_farP G z b hb))).mono (fan_tight G) le_rfl)

lemma FM_tight : (FM G).tight = (fanS G).tight ∪ (mid G).tight := rfl
lemma FM_procs : (FM G).procs = (fanS G).procs ∪ (mid G).tight ∪ ((fanS G).tight ∪ (mid G).procs) :=
  rfl

lemma retT_farP (z : Fin 3) : ∀ b ∈ retT G, FarP (b.translate (-(dz G z))) :=
  forall_retT G
    (fun a => by
      refine Polyline.forall_of_cov (Answer.Geo.lane_tiles _ _)
        (fun b e hs he => FarP.mono (Polyline.Sub.translate hs _) he) ?_
      simp only [layout]; layout_close)
    (fun a => by
      refine Polyline.forall_of_cov (TokenReturn.Geo.lane_tiles _ _)
        (fun b e hs he => FarP.mono (Polyline.Sub.translate hs _) he) ?_
      layout_close)

lemma retHull_farT (z : Fin 3) : ∀ b ∈ retHull G, FarT (b.translate (-(dz G z))) :=
  forall_retHull G (fun a => by layout_close) (fun a => by layout_close)

lemma FM_procs_far : FarSets (FM G).procs (retS G).tight := by
  refine FarSets.mono ?_ le_rfl (ret_tight G)
  rw [FM_procs]
  refine FarSets.union_left (FarSets.union_left ?_ ?_) (FarSets.union_left ?_ ?_)
  · exact (farSets_boxes (sep_retT G (fun a => by layout_close) (fun a => by layout_close))).mono (fan_procs G) le_rfl
  · exact (far_mid_tight G (fun z b hb => farT_of_farP (retT_farP G z b hb))).symm
  · exact (farSets_boxes (sep_fanT G fun c => sep_retT G (fun a => by layout_close) (fun a => by layout_close))).mono
      (fan_tight G) le_rfl
  · exact (far_mid_procs G (retT_farP G) (fun x hx y hy =>
      (sep_retT G (fun a => by layout_close) (fun a => by layout_close) y hy x hx).symm)).symm

lemma FM_tight_far : FarSets (FM G).tight (retS G).procs := by
  refine FarSets.mono ?_ le_rfl (ret_procs G)
  rw [FM_tight]
  refine FarSets.union_left ?_ ?_
  · exact (farSets_boxes (sep_fanT G fun c => sep_retHull G (fun a => by layout_close) (fun a => by layout_close))).mono
      (fan_tight G) le_rfl
  · exact (far_mid_tight G (retHull_farT G)).symm

lemma FM_tight_procs : (FM G).tight ⊆ (FM G).procs := by
  rw [FM_tight, FM_procs]
  rintro p (hp | hp)
  exacts [Or.inr (Or.inl hp), Or.inl (Or.inr hp)]

/-- **The zone path**: fan, zones, returns. -/
noncomputable def zonePath : SGate 48 6 :=
  SGate.seq (FM G) (retS G) (mid_meets_ret G) (FM_procs_far G) (FM_tight_far G)
    ((FM_procs_far G).mono (FM_tight_procs G) le_rfl)

lemma zonePath_procs : (zonePath G).procs =
    (FM G).procs ∪ (retS G).tight ∪ ((FM G).tight ∪ (retS G).procs) := rfl

end ZonePath
