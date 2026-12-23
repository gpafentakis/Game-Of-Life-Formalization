import GameOfLifeFormalization.Hardware.LoopInst
import GameOfLifeFormalization.Hardware.ZoneSpec
import Mathlib.Tactic.IntervalCases

noncomputable section

/-!
# What one tick of the global loop does

The stages' Boolean behaviour, inside out: the zone path (fan, three zones and the tails, ret)
passes its lanes straight through to the zones and returns their answers (`zp_o`, `zp_δ`, `zp_ok`);
the second stage adds the looped lanes; the first is the controller block beside the trees (`s1_o`).
-/

open LifeSet Device LGate SGate ZoneData ZoneModule ZoneStage Regions OddTree.Geo Loop ZoneBank ZonePath PathStage ControlStage
open TickMachine ZoneCore

namespace LoopSem

section ZP

variable (G : TokenReturn.Geo)

/-- The zone path's state for three zone states. -/
def zpSt (z₀ z₁ z₂ : zone.S) : (zonePath G).S := (((), (((z₀, z₁), z₂), ())), ())

/-- Zone `z`'s lanes. -/
def slice (x : Fin 48 → Bool) (z : Fin 3) : Fin 15 → Bool := fun m => x ⟨15 * z + m, by omega⟩

lemma fan_fn (x : Fin 48 → Bool) : (Fan.bus G).1.fn x = x := by rw [(Fan.bus G).2.fn]; rfl

lemma zp_idle (z₀ z₁ z₂ : zone.S) (j : ℕ) :
    (zonePath G).idle (zpSt G z₀ z₁ z₂) j = zpSt G (zone.idle z₀ j) (zone.idle z₁ j) (zone.idle z₂ j) :=
  rfl

lemma slice_0 (x : Fin 48 → Bool) :
    (fun m => x (Fin.castAdd 3 (Fin.castAdd 15 (Fin.castAdd 15 m)))) = slice x 0 := by
  funext m; simp only [slice]; congr 1; all_goals (ext; simp)
lemma slice_1 (x : Fin 48 → Bool) :
    (fun m => x (Fin.castAdd 3 (Fin.castAdd 15 (Fin.natAdd 15 m)))) = slice x 1 := by
  funext m; simp only [slice]; congr 1
lemma slice_2 (x : Fin 48 → Bool) : (fun m => x (Fin.castAdd 3 (Fin.natAdd 30 m))) = slice x 2 := by
  funext m; simp only [slice]; congr 1

/-- **The zone path's outputs**: the zones' answers, then the tails. -/
lemma zp_o (z₀ z₁ z₂ : zone.S) (x : Fin 48 → Bool) :
    (zonePath G).o (zpSt G z₀ z₁ z₂) x =
      Fin.append (Fin.append (Fin.append
        (zone.o (zone.idle z₀ (fanS G).T) (slice x 0))
        (zone.o (zone.idle z₁ (fanS G).T) (slice x 1)))
        (zone.o (zone.idle z₂ (fanS G).T) (slice x 2)))
        (fun t : Fin 3 => x (Fin.natAdd 45 t)) := by
  simp only [zonePath, FM, ZoneBank.mid, tmS, retS, fanS, seq_o, par_o, ofLGate_o, (ReturnBus.bus G).2.fn, fan_fn,
    (tmBus G).2.fn, ← slice_0, ← slice_1, ← slice_2]
  rfl

/-- **The zone path's step**: each zone idles through the fan, steps, and idles through ret. -/
lemma zp_δ (z₀ z₁ z₂ : zone.S) (x : Fin 48 → Bool) :
    (zonePath G).δ (zpSt G z₀ z₁ z₂) x =
      zpSt G (zone.idle (zone.δ (zone.idle z₀ (fanS G).T) (slice x 0)) (retS G).T)
        (zone.idle (zone.δ (zone.idle z₁ (fanS G).T) (slice x 1)) (retS G).T)
        (zone.idle (zone.δ (zone.idle z₂ (fanS G).T) (slice x 2)) (retS G).T) := by
  simp only [zonePath, FM, fanS, seq_δ, ofLGate_o, fan_fn, ← slice_0, ← slice_1, ← slice_2]
  rfl

lemma zp_ok (z₀ z₁ z₂ : zone.S) (x : Fin 48 → Bool)
    (h₀ : zone.ok (zone.idle z₀ (fanS G).T) (slice x 0))
    (h₁ : zone.ok (zone.idle z₁ (fanS G).T) (slice x 1))
    (h₂ : zone.ok (zone.idle z₂ (fanS G).T) (slice x 2)) : (zonePath G).ok (zpSt G z₀ z₁ z₂) x := by
  simp only [zonePath, FM, fanS, seq_ok, ofLGate_o, fan_fn, ← slice_0, ← slice_1, ← slice_2] at *
  exact ⟨⟨trivial, ⟨⟨h₀, h₁⟩, h₂⟩, trivial⟩, trivial⟩

end ZP

section ControlStage

variable (G : ControlStage.Geo)

/-- The controller's inputs: the answers (reversed), the looped lanes. -/
def xF (y : Fin (6 + G.w) → Bool) : Fin (245 + G.w) → Bool := fun l =>
  if h : (l : ℕ) < 3 then y ⟨2 - l, by omega⟩
  else if h' : 245 ≤ (l : ℕ) then y ⟨6 + (l - 245), by omega⟩ else false

lemma extIn_F (y : Fin (6 + G.w) → Bool) (l : Fin (245 + G.w)) :
    extIn (ι G) y (Fin.castAdd 3 l) = xF G y l := by
  have hl := l.isLt
  by_cases h : (l : ℕ) < 3
  · have e : Fin.castAdd 3 l = ι G ⟨2 - l, by omega⟩ := by
      ext; simp only [ι, Fin.val_castAdd]; rw [dif_pos (show 2 - (l : ℕ) < 3 by omega)]; simp only; omega
    rw [e, extIn_apply _ (ι_inj G), xF, dif_pos h]
  by_cases h' : 245 ≤ (l : ℕ)
  · have e : Fin.castAdd 3 l = ι G ⟨6 + (l - 245), by omega⟩ := by
      ext; simp only [ι, Fin.val_castAdd]
      rw [dif_neg (show ¬ 6 + ((l : ℕ) - 245) < 3 by omega), dif_neg (show ¬ 6 + ((l : ℕ) - 245) < 6 by omega)]
      simp only; omega
    rw [e, extIn_apply _ (ι_inj G), xF, dif_neg h, dif_pos h']
  · rw [xF, dif_neg h, dif_neg h']
    simp only [extIn, decide_eq_false_iff_not, not_exists, not_and]
    intro k hk
    have hv := congrArg Fin.val hk
    have := k.isLt
    simp only [ι, Fin.val_castAdd] at hv
    split_ifs at hv <;> simp at hv <;> omega

lemma extIn_T (y : Fin (6 + G.w) → Bool) (z : Fin 3) :
    extIn (ι G) y (Fin.natAdd (245 + G.w) z) = y ⟨3 + z, by omega⟩ := by
  have e : Fin.natAdd (245 + G.w) z = ι G ⟨3 + z, by omega⟩ := by
    have := z.isLt
    ext; simp only [ι, Fin.val_natAdd]
    rw [dif_neg (show ¬ 3 + (z : ℕ) < 3 by omega), dif_pos (show 3 + (z : ℕ) < 6 by omega)]
    simp only; omega
  rw [e, extIn_apply _ (ι_inj G)]

lemma Fpar_fn_T (y : Fin ((245 + G.w) + 3) → Bool) (z : Fin 3) (o : Fin 2) :
    (Fpar G).fn y (Fin.natAdd (245 + G.w) ⟨2 * z + o, by omega⟩) = y (Fin.natAdd (245 + G.w) z) := by
  show Fin.append _ ((T012 G).fn _) _ = _
  rw [Fin.append_right]
  show Fin.append ((tr G 0).fn _) (Fin.append ((tr G 1).fn _) ((tr G 2).fn _)) _ = _
  simp only [tr, OddTree.tree_fn]
  fin_cases z <;> fin_cases o <;> rfl

/-- **The first stage's outputs**: the controller's gated lanes and looped lanes, and the
    trees' copies of the tails. -/
lemma s1_o (y : Fin (6 + G.w) → Bool) (i : Fin (48 + G.w)) :
    (ControlStage.stage G).o () y i =
      if h : (i : ℕ) < 45 then
        (if (i : ℕ) % 15 < 14 then
          G.B.g.fn (xF G y) ⟨5 + 110 * ((i : ℕ) / 15) + Fan.gm ((i : ℕ) % 15), by unfold Fan.gm; omega⟩
        else y ⟨3 + (i : ℕ) / 15, by omega⟩)
      else if h' : (i : ℕ) < 48 then y ⟨3 + ((i : ℕ) - 45), by omega⟩
      else G.B.g.fn (xF G y) ⟨245 + ((i : ℕ) - 48), by omega⟩ := by
  have hi := i.isLt
  have hF : (fun l => extIn (ι G) y (Fin.castAdd 3 l)) = xF G y := funext (extIn_F G y)
  show (Fpar G).fn (extIn (ι G) y) (κ G i) = _
  unfold κ
  by_cases h45 : (i : ℕ) < 45
  · rw [dif_pos h45, dif_pos h45]
    by_cases h14 : (i : ℕ) % 15 < 14
    · rw [if_pos h14, if_pos h14, Fpar_fn_lt, hF]
    · rw [if_neg h14, if_neg h14]
      have e : (⟨245 + G.w + 2 * ((i : ℕ) / 15) + 1, by omega⟩ : Fin ((245 + G.w) + 6)) =
          Fin.natAdd (245 + G.w) ⟨2 * ((⟨(i : ℕ) / 15, by omega⟩ : Fin 3) : ℕ) + ((1 : Fin 2) : ℕ),
            by simp; omega⟩ := by
        ext; simp; omega
      rw [e, Fpar_fn_T, extIn_T]
  · rw [dif_neg h45, dif_neg h45]
    by_cases h48 : (i : ℕ) < 48
    · rw [dif_pos h48, dif_pos h48]
      have e : (⟨245 + G.w + 2 * ((i : ℕ) - 45), by omega⟩ : Fin ((245 + G.w) + 6)) =
          Fin.natAdd (245 + G.w) ⟨2 * ((⟨(i : ℕ) - 45, by omega⟩ : Fin 3) : ℕ) + ((0 : Fin 2) : ℕ),
            by simp; omega⟩ := by
        ext; simp
      rw [e, Fpar_fn_T, extIn_T]
    · rw [dif_neg h48, dif_neg h48, Fpar_fn_lt, hF]

end ControlStage

section PathStage

variable (G : PathStage.Geo)

lemma loopS_o (u : (loopS G).S) (x : Fin G.w → Bool) : (loopS G).o u x = x := by
  show (loopGeo G).bus.1.fn x = x
  rw [(loopGeo G).bus.2.fn]; rfl

end PathStage

section Loop

variable (G : ControlStage.Geo)

/-- The loop's state for three zone states. -/
def gSt (z₀ z₁ z₂ : zone.S) : (GlobalLoop.g G).S := ((), (zpSt (tg G) z₀ z₁ z₂, ()))

/-- The zone inputs of the second stage. -/
def zin2 (y : Fin (48 + G.w) → Bool) (z : Fin 3) : Fin 15 → Bool := slice (fun i => y (Fin.castAdd G.w i)) z

/-- **The loop's outputs.** -/
lemma g_o (z₀ z₁ z₂ : zone.S) (x : Fin (6 + G.w) → Bool) :
    (GlobalLoop.g G).o (gSt G z₀ z₁ z₂) x =
      let y := (ControlStage.stage G).o () x
      let T := (ControlStage.stage G).T + (fanS (tg G)).T
      Fin.append (Fin.append (Fin.append (Fin.append
        (zone.o (zone.idle (zone.idle z₀ (ControlStage.stage G).T) (fanS (tg G)).T) (zin2 G y 0))
        (zone.o (zone.idle (zone.idle z₁ (ControlStage.stage G).T) (fanS (tg G)).T) (zin2 G y 1)))
        (zone.o (zone.idle (zone.idle z₂ (ControlStage.stage G).T) (fanS (tg G)).T) (zin2 G y 2)))
        (fun t : Fin 3 => y (Fin.castAdd G.w (Fin.natAdd 45 t))))
        (fun i => y (Fin.natAdd 48 i)) := by
  unfold GlobalLoop.g
  rw [seq_o]
  show (PathStage.stage G.toS2).o ((zonePath (tg G)).idle (zpSt (tg G) z₀ z₁ z₂) (ControlStage.stage G).T, ()) _ = _
  unfold PathStage.stage; rw [par_o, loopS_o, zp_idle, zp_o]
  rfl

/-- **The loop's step.** -/
lemma g_δ (z₀ z₁ z₂ : zone.S) (x : Fin (6 + G.w) → Bool) :
    (GlobalLoop.g G).δ (gSt G z₀ z₁ z₂) x =
      let y := (ControlStage.stage G).o () x
      gSt G
        (zone.idle (zone.δ (zone.idle (zone.idle z₀ (ControlStage.stage G).T) (fanS (tg G)).T) (zin2 G y 0))
          (retS (tg G)).T)
        (zone.idle (zone.δ (zone.idle (zone.idle z₁ (ControlStage.stage G).T) (fanS (tg G)).T) (zin2 G y 1))
          (retS (tg G)).T)
        (zone.idle (zone.δ (zone.idle (zone.idle z₂ (ControlStage.stage G).T) (fanS (tg G)).T) (zin2 G y 2))
          (retS (tg G)).T) := by
  unfold GlobalLoop.g
  rw [seq_δ]
  show ((), (PathStage.stage G.toS2).δ ((zonePath (tg G)).idle (zpSt (tg G) z₀ z₁ z₂) (ControlStage.stage G).T, ()) _) = _
  rw [show ∀ zp x, (PathStage.stage G.toS2).δ (zp, ()) x = ((zonePath (tg G)).δ zp
    (fun i => x (Fin.castAdd G.w i)), ()) from fun _ _ => rfl, zp_idle, zp_δ]
  rfl

lemma g_ok (z₀ z₁ z₂ : zone.S) (x : Fin (6 + G.w) → Bool)
    (hc : x ⟨6 + G.cst, by have := G.hcst; omega⟩ = true)
    (h₀ : zone.ok (zone.idle (zone.idle z₀ (ControlStage.stage G).T) (fanS (tg G)).T) (zin2 G ((ControlStage.stage G).o () x) 0))
    (h₁ : zone.ok (zone.idle (zone.idle z₁ (ControlStage.stage G).T) (fanS (tg G)).T) (zin2 G ((ControlStage.stage G).o () x) 1))
    (h₂ : zone.ok (zone.idle (zone.idle z₂ (ControlStage.stage G).T) (fanS (tg G)).T) (zin2 G ((ControlStage.stage G).o () x) 2)) :
    (GlobalLoop.g G).ok (gSt G z₀ z₁ z₂) x := by
  unfold GlobalLoop.g
  rw [seq_ok]
  refine ⟨hc, ?_⟩
  show (PathStage.stage G.toS2).ok ((zonePath (tg G)).idle (zpSt (tg G) z₀ z₁ z₂) (ControlStage.stage G).T, ()) _
  refine ⟨?_, trivial⟩
  rw [zp_idle]
  exact zp_ok _ _ _ _ _ h₀ h₁ h₂

end Loop

section Ctl

open Controller LoopInst CounterMachine

variable {S V : Type} [Fintype S] [DecidableEq S] [Inhabited S] [Fintype V] [DecidableEq V]
  [Inhabited V] (δ : S → Act Reg S) (disp : S → V)

lemma geo_w : (geo δ disp).w = nL S V + 1 + (ctrl δ disp).a := rfl

/-- The junk: the ancilla lanes. -/
abbrev Jk := Fin (ctrl δ disp).a → Bool

/-- **The loop's signals**: answers, tails (on), the looped lanes (control, halt,
    display), the constant (on), the junk. -/
noncomputable def sx (c : Ctl Reg S) (a : Reg → Bool) (j : Jk δ disp) : Fin (6 + w δ disp) → Bool :=
  fun k =>
    if h : (k : ℕ) < 3 then a (regOf ⟨k, h⟩)
    else if (k : ℕ) < 6 then true
    else if h₁ : (k : ℕ) - 6 < nL S V then loopBit δ disp c (k - 6)
    else if h₂ : (k : ℕ) - 6 = nL S V then true
    else j ⟨k - 7 - nL S V, by have := k.isLt; have := w_eq δ disp; omega⟩

/-- The next junk: the ancillas' outputs. -/
noncomputable def jn (c : Ctl Reg S) (a : Reg → Bool) (j : Jk δ disp) : Jk δ disp := fun t =>
  (blk δ disp).g.fn (xF (geo δ disp) (sx δ disp c a j)) ⟨246 + nL S V + t, by have := t.isLt; have := geo_w δ disp; have := w_eq δ disp; omega⟩

lemma sx_cst (c : Ctl Reg S) (a : Reg → Bool) (j : Jk δ disp) :
    sx δ disp c a j ⟨6 + nL S V, by have := geo_w δ disp; have := w_eq δ disp; omega⟩ = true := by
  simp only [sx, Fin.val_mk]
  rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos (by omega)]

lemma xF_sx (c : Ctl Reg S) (a : Reg → Bool) (j : Jk δ disp) (l : ℕ) (hl : 245 ≤ l)
    (hl' : l < 245 + (geo δ disp).w) :
    xF (geo δ disp) (sx δ disp c a j) ⟨l, hl'⟩ =
      sx δ disp c a j ⟨6 + (l - 245), by have := geo_w δ disp; have := w_eq δ disp; omega⟩ := by
  simp only [xF]; rw [dif_neg (by omega), dif_pos hl]; rfl

/-- **The block computes the controller** on the loop's signals. -/
lemma ctrl_out (c : Ctl Reg S) (a : Reg → Bool) (j : Jk δ disp) (l : ℕ) (hl : l < 245 + nL S V + 1) :
    (blk δ disp).g.fn (xF (geo δ disp) (sx δ disp c a j)) ⟨l, by have := geo_w δ disp; have := w_eq δ disp; omega⟩ =
      Controller.out δ disp c a l := by
  have hc : xF (geo δ disp) (sx δ disp c a j) ⟨245 + nL S V, by have := geo_w δ disp; have := w_eq δ disp; omega⟩ = true := by
    rw [xF_sx δ disp c a j _ (by omega)]
    simp only [Nat.add_sub_cancel_left]
    exact sx_cst δ disp c a j
  rw [blk_fn, (ctrl δ disp).hB _ hc l hl]
  congr 1
  · apply readCtl_eq
    intro i
    have hi := i.isLt
    have hnL : nL S V = nC S + 1 + nV V := rfl
    show xF (geo δ disp) (sx δ disp c a j)
      ⟨245 + (i : ℕ), by have := geo_w δ disp; omega⟩ = _
    rw [xF_sx δ disp c a j _ (by omega)]
    have e : 6 + (245 + (i : ℕ) - 245) - 6 = i := by omega
    simp only [sx, loopBit, e]
    split_ifs <;> first | omega | rfl
  · funext r
    cases r <;> simp [readAns, xF, sx, grpOf, regOf]

lemma gm_eq (m : ℕ) : Fan.gm m = gperm m := rfl

/-- The controller's gated lanes carry the commands' pulses. -/
lemma out_gated (c : Ctl Reg S) (a : Reg → Bool) (z : Fin 3) (m : ℕ) (hm : m < 14) :
    Controller.out δ disp c a (5 + 110 * z + Fan.gm m) = gbit ((control δ c a).2 (regOf z)) m := by
  have hg : Fan.gm m < 14 := by rw [gm_eq]; unfold gperm; omega
  have hz := z.isLt
  unfold Controller.out
  rw [if_neg (by omega), dif_pos (by omega)]
  have e1 : (5 + 110 * (z : ℕ) + Fan.gm m - 5) % 110 = Fan.gm m := by omega
  have e2 : (5 + 110 * (z : ℕ) + Fan.gm m - 5) / 110 = z := by omega
  rw [if_pos (by omega)]
  simp only [gm_eq] at e1 e2 ⊢
  simp only [e1, e2, (by unfold gperm; omega : gperm (gperm m) = m)]

/-- **The zones' inputs** are the commands' lane bits. -/
lemma zin_eq (c : Ctl Reg S) (a : Reg → Bool) (j : Jk δ disp) (z : Fin 3) :
    zin2 (geo δ disp) ((ControlStage.stage (geo δ disp)).o () (sx δ disp c a j)) z =
      ZoneModule.zin ((control δ c a).2 (regOf z)) := by
  funext m
  have hz := z.isLt; have hm := m.isLt
  simp only [zin2, slice, ZoneModule.zin]
  rw [s1_o]
  simp only [Fin.val_castAdd, Fin.val_mk]
  rw [dif_pos (by omega)]
  have e1 : (15 * (z : ℕ) + m) / 15 = z := by omega
  have e2 : (15 * (z : ℕ) + m) % 15 = m := by omega
  by_cases h14 : (m : ℕ) < 14
  · rw [if_pos (by omega), if_pos h14]
    have e : (⟨5 + 110 * ((15 * (z : ℕ) + m) / 15) + Fan.gm ((15 * (z : ℕ) + m) % 15), by
        unfold Fan.gm; have := geo_w δ disp; omega⟩ : Fin (245 + (geo δ disp).w)) =
        ⟨5 + 110 * (z : ℕ) + Fan.gm m, by unfold Fan.gm; have := geo_w δ disp; omega⟩ := by
      ext; simp only [e1, e2]
    rw [e]
    have hb : 5 + 110 * (z : ℕ) + Fan.gm m < 245 + nL S V + 1 := by unfold Fan.gm; omega
    rw [show (geo δ disp).B = blk δ disp from rfl]
    erw [ctrl_out δ disp c a j _ hb, out_gated δ disp c a z m h14]
  · rw [if_neg (by omega), if_neg h14]
    simp only [sx, Fin.val_mk]
    rw [dif_neg (by omega), if_pos (by omega)]

lemma zone_idle (p : zone.S) (j : ℕ) : zone.idle p j = ((), idleSt G₀ p.2 j) := by
  unfold ZoneModule.zone ZoneStage.zone; rfl

/-- **A register's tick in the loop.** -/
noncomputable def nxt (st : St) (c : Cmd) : St :=
  idleSt G₀ (next G₀ (waitSt (idleSt G₀ (idleSt G₀ st (ControlStage.stage (geo δ disp)).T) (fanS (tg (geo δ disp))).T) Frame.feedLatency) c)
    (retS (tg (geo δ disp))).T

/-- The loop's state for three registers. -/
noncomputable def sst (zs : Reg → St) : (loop δ disp).S :=
  gSt (geo δ disp) ((), zs .L) ((), zs .R) ((), zs .S)

lemma pre_valid {st : St} (hv : Valid G₀ st) :
    Valid G₀ (idleSt G₀ (idleSt G₀ st (ControlStage.stage (geo δ disp)).T) (fanS (tg (geo δ disp))).T) ∧
      (idleSt G₀ (idleSt G₀ st (ControlStage.stage (geo δ disp)).T) (fanS (tg (geo δ disp))).T).reg = st.reg := by
  have h4 : ∀ t : ℕ, Kit.period ∣ t → 4 ∣ t := fun t h => (by norm_num : (4 : ℕ) ∣ Kit.period).trans h
  obtain ⟨e₁, v₁⟩ := idleSt_valid hv (h4 _ (ControlStage.stage (geo δ disp)).hT)
  obtain ⟨e₂, v₂⟩ := idleSt_valid v₁ (h4 _ (fanS (tg (geo δ disp))).hT)
  exact ⟨v₂, by rw [e₂, reg_wait, e₁, reg_wait]⟩

lemma nxt_spec (st : St) (c : Cmd) (hv : Valid G₀ st) (hl : Legal st.reg c) :
    Valid G₀ (nxt δ disp st c) ∧ (nxt δ disp st c).reg = st.reg.act c := by
  have h4 : ∀ t : ℕ, Kit.period ∣ t → 4 ∣ t := fun t h => (by norm_num : (4 : ℕ) ∣ Kit.period).trans h
  obtain ⟨v, e⟩ := pre_valid δ disp hv
  have v' := valid_wait G₀ v (t := Frame.feedLatency) (by simp only [consts]; norm_num)
  obtain ⟨vn, en⟩ := next_spec G₀ v' (c := c) (by rw [reg_wait, e]; exact hl)
  obtain ⟨e₃, v₃⟩ := idleSt_valid vn (h4 _ (retS (tg (geo δ disp))).hT)
  refine ⟨by unfold nxt; exact v₃, ?_⟩
  unfold nxt
  rw [e₃, reg_wait, en, reg_wait, e]

lemma regOf_0 : regOf 0 = .L := rfl
lemma regOf_1 : regOf 1 = .R := rfl
lemma regOf_2 : regOf 2 = .S := rfl

lemma answer_eq (c : Cmd) (r : AReg) : decide (c = .probe ∧ r.val ≠ 0) = AReg.answer c r := by
  cases c <;> simp [AReg.answer]


/-- A zone through one tick of the loop: idle through the first stage and the fan, step,
    idle through the return. -/
lemma zone_full (st : St) (T₁ T₂ T₃ : ℕ) (c : Cmd)
    (hv : Valid G₀ (idleSt G₀ (idleSt G₀ st T₁) T₂)) (hl : Legal (idleSt G₀ (idleSt G₀ st T₁) T₂).reg c) :
    zone.idle (zone.δ (zone.idle (zone.idle ((), st) T₁) T₂) (ZoneModule.zin c)) T₃ =
      ((), idleSt G₀ (next G₀ (waitSt (idleSt G₀ (idleSt G₀ st T₁) T₂) Frame.feedLatency) c) T₃) := by
  simp only [zone_idle]
  have e := (zone_tick () _ hv c hl).2.1
  exact congrArg (fun x => ((), idleSt G₀ x T₃)) e

lemma zone_ok_full (st : St) (T₁ T₂ : ℕ) (c : Cmd)
    (hv : Valid G₀ (idleSt G₀ (idleSt G₀ st T₁) T₂)) (hl : Legal (idleSt G₀ (idleSt G₀ st T₁) T₂).reg c) :
    zone.ok (zone.idle (zone.idle ((), st) T₁) T₂) (ZoneModule.zin c) := by
  simp only [zone_idle]
  exact (zone_tick () _ hv c hl).1

lemma zone_o_full (st : St) (T₁ T₂ : ℕ) (c : Cmd)
    (hv : Valid G₀ (idleSt G₀ (idleSt G₀ st T₁) T₂)) (hl : Legal (idleSt G₀ (idleSt G₀ st T₁) T₂).reg c)
    (he : (idleSt G₀ (idleSt G₀ st T₁) T₂).reg = st.reg) :
    zone.o (zone.idle (zone.idle ((), st) T₁) T₂) (ZoneModule.zin c) = fun _ => AReg.answer c st.reg := by
  simp only [zone_idle]
  have e := (zone_tick () _ hv c hl).2.2
  rw [answer_eq, he] at e
  exact e

lemma out_loop (c : Ctl Reg S) (a : Reg → Bool) (l : ℕ) (h₁ : 245 ≤ l) (h₂ : l ≤ 245 + nL S V) :
    Controller.out δ disp c a l =
      if l - 245 < nL S V then loopBit δ disp (control δ c a).1 (l - 245) else true := by
  have hn : nIn S V = 245 + nL S V := rfl
  have hlp : lp0 = 245 := rfl
  unfold Controller.out
  grind

lemma sx_hi (c : Ctl Reg S) (a : Reg → Bool) (j : Jk δ disp) (k : ℕ) (hk : k < 6 + w δ disp) (h6 : 6 ≤ k) :
    sx δ disp c a j ⟨k, hk⟩ =
      if h₁ : k - 6 < nL S V then loopBit δ disp c (k - 6)
      else if h₂ : k - 6 = nL S V then true
      else j ⟨k - 7 - nL S V, by have := w_eq δ disp; omega⟩ := by
  unfold sx
  grind

/-- **One tick of the loop** is one tick of the tick machine. -/
theorem tick (c : Ctl Reg S) (a : Reg → Bool) (zs : Reg → St) (j : Jk δ disp)
    (hv : ∀ r, Valid G₀ (zs r)) (hl : ∀ r, Legal (zs r).reg ((control δ c a).2 r)) :
    (loop δ disp).ok (sst δ disp zs) (sx δ disp c a j) ∧
    (loop δ disp).δ (sst δ disp zs) (sx δ disp c a j) =
      sst δ disp (fun r => nxt δ disp (zs r) ((control δ c a).2 r)) ∧
    (loop δ disp).o (sst δ disp zs) (sx δ disp c a j) =
      sx δ disp (control δ c a).1 (fun r => AReg.answer ((control δ c a).2 r) (zs r).reg)
        (jn δ disp c a j) := by
  have pv := fun r => pre_valid δ disp (hv r)
  have pl : ∀ r, Legal (idleSt G₀ (idleSt G₀ (zs r) (ControlStage.stage (geo δ disp)).T)
      (fanS (tg (geo δ disp))).T).reg ((control δ c a).2 r) := fun r => by
    rw [(pv r).2]; exact hl r
  have hin := zin_eq δ disp c a j
  unfold LoopInst.loop sst
  refine ⟨?_, ?_, ?_⟩
  · refine g_ok _ _ _ _ _ (sx_cst δ disp c a j) ?_ ?_ ?_ <;>
      simp only [hin, regOf_0, regOf_1, regOf_2]
    exacts [zone_ok_full _ _ _ _ (pv .L).1 (pl .L), zone_ok_full _ _ _ _ (pv .R).1 (pl .R),
      zone_ok_full _ _ _ _ (pv .S).1 (pl .S)]
  · rw [g_δ]; simp only [hin, regOf_0, regOf_1, regOf_2]
    rw [zone_full _ _ _ _ _ (pv .L).1 (pl .L), zone_full _ _ _ _ _ (pv .R).1 (pl .R),
      zone_full _ _ _ _ _ (pv .S).1 (pl .S)]
    rfl
  · rw [g_o]; simp only [hin, regOf_0, regOf_1, regOf_2]
    rw [zone_o_full _ _ _ _ (pv .L).1 (pl .L) (pv .L).2, zone_o_full _ _ _ _ (pv .R).1 (pl .R) (pv .R).2,
      zone_o_full _ _ _ _ (pv .S).1 (pl .S) (pv .S).2]
    funext ⟨k, hk⟩
    have hw := geo_w δ disp; have hw' := w_eq δ disp; have hn : nIn S V = 245 + nL S V := rfl
    simp only [Fin.append_val, s1_o, Fin.val_natAdd, Fin.val_castAdd]
    split_ifs <;> (try omega) <;> try (interval_cases k <;> rfl)
    rw [show (geo δ disp).B = blk δ disp from rfl]
    by_cases hc : k - 6 ≤ nL S V
    · have e : (⟨245 + (48 + (k - (1 + 1 + 1 + 3)) - 48), by omega⟩ : Fin (245 + (geo δ disp).w)) =
          ⟨245 + (k - 6), by omega⟩ := by ext; simp only; omega
      rw [e]
      erw [ctrl_out δ disp c a j (245 + (k - 6)) (by omega),
        out_loop δ disp c a (245 + (k - 6)) (by omega) (by omega), sx_hi δ disp _ _ _ k (by omega) (by omega)]
      by_cases hl : k - 6 < nL S V
      · rw [if_pos (by omega), dif_pos hl, show 245 + (k - 6) - 245 = k - 6 by omega]
      · rw [if_neg (by omega), dif_neg hl, dif_pos (by omega)]
    · erw [sx_hi δ disp _ _ _ k (by omega) (by omega)]
      rw [dif_neg (by omega), dif_neg (by omega)]
      simp only [jn]
      congr 1; ext; simp only; omega

end Ctl

end LoopSem
