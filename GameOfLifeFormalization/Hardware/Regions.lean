import GameOfLifeFormalization.Hardware.Place
import GameOfLifeFormalization.Hardware.ZoneModule

noncomputable section

/-!
# Regions of the stages

Stages are separated by `FarSets` on their `tight` and `procs` (`SGate.seq`, `SGate.par`). `LGate`
stages use `boxSet` of their box lists; a zone moved by `d` lies in `d +` (a hull box ∪ the register
strip, 13 factory boxes in a hull `FH`, and the probe box `PB`). So box-vs-zone separation is four
linear facts per box (`FarT`, `FarP`), and zone-vs-zone a few more (`zones_far`).
-/

set_option linter.unusedVariables false

namespace Regions

open LifeSet Device LGate SGate ZoneData ZoneModule ZoneStage Register

lemma farSets_boxes {A B : List BoundingBox} (h : BoxesSep A B) :
    FarSets (boxSet A) (boxSet B) := by
  rintro p ⟨a, ha, hp⟩ q ⟨b, hb, hq⟩
  exact far_of_boxes (h a ha b hb) hp hq

lemma boxSet_append (A B : List BoundingBox) : boxSet (A ++ B) = boxSet A ∪ boxSet B := by
  ext p; simp only [boxSet, List.mem_append, Set.mem_setOf_eq, Set.mem_union, or_and_right,
    exists_or]

lemma boxSet_mono {bs E : List BoundingBox} (h : Covered bs E) : boxSet bs ⊆ boxSet E :=
  ZoneStage.boxSet_mono h

lemma inBox_translate {b : BoundingBox} {d p : ℤ × ℤ} :
    InBox (b.translate d) p ↔ InBox b (p - d) := by
  unfold InBox BoundingBox.translate
  simp only [Prod.fst_sub, Prod.snd_sub]
  constructor <;> (intro h; omega)

/-- A box list in the frame moved by `d`. -/
def moved (X : List BoundingBox) (d : ℤ × ℤ) : List BoundingBox := X.map (·.translate (-d))

lemma boxSet_eq_shift (X : List BoundingBox) (d : ℤ × ℤ) :
    boxSet X = shift (boxSet (moved X d)) d := by
  ext p
  simp [boxSet, moved, mem_shift, inBox_translate]

/-- Hull of the zone feed's bodies (`ZoneModule.ZT`): from the token's corner tile over the top
    (73 rows above its vertex) down to the probe lane's band, from the token's skewer (`bandT`, 70
    columns past its start `cut - 3`) to the comb's forks (148 columns past `forkB`). -/
def HT : BoundingBox := ⟨tokTop - 73, probeRow + kitG.A₂, cut - 3 + 70, forkB + 148⟩
/-- Hull of the zone feed's work (`ZoneModule.ZP`), and of `HT`: three cells more, and from the
    lanes' start. -/
def HP : BoundingBox := ⟨tokTop - 76, probeRow + kitG.A₂, -Frame.zoneReach - 3, forkB + 151⟩
/-- Hull of the 13 factory boxes: a box lies within rows `-84..83` and columns `-79..85` of its
    glider (`Factory.box_rel`), which is on row `σf` and column `σf + L`, `σL ≤ σf ≤ σ₀`
    (`σf_le`), `-7 ≤ L ≤ 12` (`fLane_bounds`). -/
def FH : BoundingBox := ⟨G₀.σL - 84, G₀.σ₀ + 83, G₀.σL - 7 - 79, G₀.σ₀ + 12 + 85⟩
/-- The probe box: the probe's track through the core's run (`ZoneCore.Geo.pbox`). -/
def PB : BoundingBox := ⟨-6, 3, -32, 2 * ZoneData.coreM + 4⟩

lemma hulls : Covered ZT [HT] ∧ Covered ZP [HP] := by
  decide +kernel

lemma factories_FH (k : Fin 13) :
    ((Factory.box (ZoneCore.fVar k)).translate (G₀.off k)).Sub FH := by
  have := Factory.box_rel (ZoneCore.fVar k)
  have := G₀.σf_le k
  have := ZoneCore.fLane_bounds k
  simp only [BoundingBox.Sub, BoundingBox.translate, FH, ZoneCore.Geo.off, Factory.offset] at *
  omega

lemma HT_sub : HT.Sub HP := by unfold HT HP BoundingBox.Sub; simp only [consts]; norm_num

/-- Where a zone works: the hull, the strip, the factories, the probe. -/
lemma zone_procs : zone.procs ⊆ boxSet [HP] ∪ ZoneCore.procs G₀ := by
  have hT : boxSet feed.tight ⊆ boxSet [HP] := boxSet_mono (feed_spec.tight.trans (hulls.1.trans
    (fun b hb => ⟨HP, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hb; subst hb; exact HT_sub⟩)))
  rintro p (((hp | hp) | (hp | hp)))
  exacts [Or.inl (boxSet_mono (feed_spec.procs.trans hulls.2) hp), Or.inr (rest_sub_procs G₀ hp),
    Or.inl (hT hp), Or.inr hp]

/-- A box far from a zone's bodies (zone frame). -/
def FarT (b : BoundingBox) : Prop := BoxSep b HT ∧ FarRest G₀ b

/-- A box far from a zone's work (zone frame). -/
def FarP (b : BoundingBox) : Prop := BoxSep b HP ∧ FarStrip G₀ b ∧ BoxSep b FH ∧ BoxSep b PB

/-- Far from a zone's work, for a sub-box. -/
lemma FarP.mono {b e : BoundingBox} (h : b.Sub e) (he : FarP e) : FarP b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold FarP FarStrip BoxSep at *
  omega

lemma farT_sets {X : List BoundingBox} (h : ∀ b ∈ X, FarT b) : FarSets (boxSet X) zone.tight := by
  intro p hp q hq
  obtain ⟨b, hb, hpb⟩ := hp
  rcases hq with hq | hq
  · obtain ⟨e, he, hqe⟩ := boxSet_mono (feed_spec.tight.trans hulls.1) hq
    simp only [List.mem_singleton] at he; subst he
    exact far_of_boxes (h b hb).1 hpb hqe
  · exact far_rest G₀ (h b hb).2 hpb hq

lemma farP_sets {X : List BoundingBox} (h : ∀ b ∈ X, FarP b) : FarSets (boxSet X) zone.procs := by
  intro p hp q hq
  obtain ⟨b, hb, hpb⟩ := hp
  rcases zone_procs hq with ⟨e, he, hqe⟩ | hq
  · simp only [List.mem_singleton] at he; subst he
    exact far_of_boxes (h b hb).1 hpb hqe
  · obtain ⟨-, hs, hf, hp⟩ := h b hb
    refine far_procs G₀ ⟨hs, fun k => BoxSep.of_sub (show b.Sub b by unfold BoundingBox.Sub; omega)
      (factories_FH k) hf, by simpa [PB, G₀] using hp⟩ hpb hq

/-- Zone moved by `d`. -/
noncomputable def Z (d : ℤ × ℤ) : SGate 15 1 := zone.translate d

lemma farT_shift {X : List BoundingBox} {d : ℤ × ℤ} (h : ∀ b ∈ X, FarT (b.translate (-d))) :
    FarSets (boxSet X) (Z d).tight := by
  rw [boxSet_eq_shift X d]
  exact farSets_shift (farT_sets (List.forall_mem_map.mpr h)) d

lemma farP_shift {X : List BoundingBox} {d : ℤ × ℤ} (h : ∀ b ∈ X, FarP (b.translate (-d))) :
    FarSets (boxSet X) (Z d).procs := by
  rw [boxSet_eq_shift X d]
  exact farSets_shift (farP_sets (List.forall_mem_map.mpr h)) d

lemma Z_tight_procs (d : ℤ × ℤ) : (Z d).tight ⊆ (Z d).procs := by
  intro p hp
  change p - d ∈ zone.tight at hp
  exact hp.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inl (Or.inr h))

/-- The work region of a zone, coarsely. -/
def zoneBoxes : List BoundingBox := [HP, FH, PB]

lemma zone_procs' : zone.procs ⊆ boxSet zoneBoxes ∪ ZoneCore.Geo.strip G₀ := by
  intro p hp
  rcases zone_procs hp with ⟨e, he, hpe⟩ | ((hs | ⟨_, ⟨k, rfl⟩, hk⟩) | hpb)
  · simp only [List.mem_singleton] at he; subst he
    exact Or.inl ⟨HP, by simp [zoneBoxes], hpe⟩
  · exact Or.inr hs
  · refine Or.inl ⟨FH, by simp [zoneBoxes], ?_⟩
    exact InBox.mono hk (factories_FH k)
  · refine Or.inl ⟨PB, by simp [zoneBoxes], ?_⟩
    simp only [ZoneCore.Geo.pbox, Set.mem_setOf_eq] at hpb
    simp only [InBox, PB, ZoneData.coreM]; simp only [G₀, ZoneData.coreM] at hpb
    push_cast at hpb; omega

lemma Z_procs_sub (d : ℤ × ℤ) :
    (Z d).procs ⊆ boxSet (moved zoneBoxes (-d)) ∪ shift (ZoneCore.Geo.strip G₀) d := by
  intro p hp
  refine (zone_procs' hp).imp (fun hp => ?_) id
  rw [boxSet_eq_shift (moved zoneBoxes (-d)) d]
  simp only [moved, List.map_map, mem_shift]
  convert hp using 2
  ext b; simp [Function.comp, BoundingBox.translate]

/-- Two strips whose lanes are far apart are far apart. -/
lemma strips_far (d e : ℤ × ℤ) (h : 80 ≤ (e.2 - e.1) - (d.2 - d.1)) :
    FarSets (shift (ZoneCore.Geo.strip G₀) d) (shift (ZoneCore.Geo.strip G₀) e) := by
  intro p hp q hq
  obtain ⟨-, h1, h2, -⟩ := hp
  obtain ⟨-, h3, h4, -⟩ := hq
  simp only [Register.lane, Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4
  unfold Far; omega

/-- **Two zones far apart**: their boxes far apart, each box far from the other's strip, and
    the strips' lanes far apart. -/
lemma zones_far (d e : ℤ × ℤ) (hb : BoxesSep (moved zoneBoxes (-d)) (moved zoneBoxes (-e)))
    (hde : ∀ b ∈ zoneBoxes, FarStrip G₀ ((b.translate d).translate (-e)))
    (hed : ∀ b ∈ zoneBoxes, FarStrip G₀ ((b.translate e).translate (-d)))
    (hl : 80 ≤ (e.2 - e.1) - (d.2 - d.1)) : FarSets (Z d).procs (Z e).procs := by
  have hd := Z_procs_sub d
  have he := Z_procs_sub e
  intro p hp q hq
  rcases hd hp with hp | hp <;> rcases he hq with hq | hq
  · exact farSets_boxes hb p hp q hq
  · obtain ⟨b, hb', hpb⟩ := hp
    simp only [moved, List.mem_map, neg_neg] at hb'
    obtain ⟨c, hc, rfl⟩ := hb'
    have := far_strip G₀ (hde c hc) (p := p - e)
      (by rw [inBox_translate, inBox_translate]; rw [inBox_translate] at hpb; simpa using hpb) hq
    unfold Far at this ⊢; simp only [Prod.fst_sub, Prod.snd_sub] at this; omega
  · obtain ⟨b, hb', hqb⟩ := hq
    simp only [moved, List.mem_map, neg_neg] at hb'
    obtain ⟨c, hc, rfl⟩ := hb'
    have := far_strip G₀ (hed c hc) (p := q - d)
      (by rw [inBox_translate, inBox_translate]; rw [inBox_translate] at hqb; simpa using hqb) hp
    unfold Far at this ⊢; simp only [Prod.fst_sub, Prod.snd_sub] at this; omega
  · exact strips_far d e hl p hp q hq

end Regions
