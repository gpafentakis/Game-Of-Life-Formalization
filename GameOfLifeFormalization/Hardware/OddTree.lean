import GameOfLifeFormalization.Hardware.KitTiles
import GameOfLifeFormalization.Hardware.TokenReturn

noncomputable section

/-!
# The token trees

Zone `z`'s token arrives at `P_z = (Prow, xf)` heading south at lag 0. Tree `z` takes it to a fork
at `(Rf − 30, xf)`, `Rf = forkRow + forkStep z`: the straight copy (lag 0) goes `SW` at row `Rs`,
west, `WN` at column `xt`, north to `B_z = (bRow + bStep z, xt)`; the branch (lag 2) goes east, `ES`
at `xc = xo + xcOff − xcStep z`, south to `A_z` at lag 0. Both take `treeLat + treeLatStep z` (`Rs`
is solved for it); the whole tree takes the controller's latency `2 xo + 1200 k`. The constants are
`TokenReturn`'s.
-/

set_option linter.unusedVariables false

namespace OddTree

open LGate LGate.Piece Loop Route
open TokenReturn (treeLat treeLatStep)

/-- The fork turned for the tree: input south, straight copy south, branch east (lags 0, 0, 2). -/
def forkS : LGate 1 2 := forkLGate.rotate.rotate.rotate

lemma forkS_inp : forkS.inp 0 = ⟨.south, (-30, -71), 0⟩ := rfl
lemma forkS_out0 : forkS.out 0 = ⟨.south, (210, -71), 0⟩ := rfl
lemma forkS_out1 : forkS.out 1 = ⟨.east, (71, 15), 2⟩ := rfl
lemma forkS_tight : forkS.tight = [⟨2, 103, -148, -15⟩] := rfl
lemma forkS_procs : forkS.procs = [⟨-33, 217, -151, 23⟩] := rfl

open TokenReturn in
/-- The row of the straight copy's west run for zone 0, and its step: the copy leaves the fork
    240 rows below its row, runs to `Rs`, `df` west and up to `B_z`, two generations a cell and
    `176` for its two turns, as long as the branch (`treeLat + treeLatStep z`). -/
@[consts] def rsRow : ℤ := (forkRow + 240 + bRow - df + ((treeLat : ℤ) - 176) / 2) / 2
open TokenReturn in
@[consts] def rsStep : ℤ := (forkStep + bStep + (treeLatStep : ℤ) / 2) / 2

variable (G : TokenReturn.Geo) (z : Fin 3)

namespace Geo

def Rf (z : Fin 3) : ℤ := TokenReturn.forkRow + TokenReturn.forkStep * Frame.zz z
/-- The row of the straight copy's west run. -/
def Rs (z : Fin 3) : ℤ := rsRow + rsStep * Frame.zz z
def xc (G : TokenReturn.Geo) (z : Fin 3) : ℤ := G.xo + TokenReturn.xcOff - TokenReturn.xcStep * Frame.zz z
def Bz (z : Fin 3) : ℤ := TokenReturn.bRow + TokenReturn.bStep * Frame.zz z
/-- Where the branch ends: the fan's token turns down here, one zone further each `zonePitch`
    rows, and `xcStep` more as `xc` moves west. -/
def Az (z : Fin 3) : ℤ := TokenReturn.aRow + (Frame.zonePitch + TokenReturn.xcStep) * Frame.zz z
/-- The descent's periods: the controller's latency `2 xo + 1200 k`, less the fork and its rays
    (`600`) and the branch, in periods. -/
def nd (G : TokenReturn.Geo) (z : Fin 3) : ℕ :=
  G.xo / 2 + 300 * G.k - 150 - TokenReturn.treeLat / 4 - TokenReturn.treeLatStep / 4 * (z : ℕ)

lemma nd_ok (G : TokenReturn.Geo) (z : Fin 3) : Kit.ships ≤ nd G z ∧ Kit.ships ∣ nd G z := by
  obtain ⟨t, ht⟩ := G.hxo
  have := G.hxo'
  unfold nd
  have h2 : G.xo / 2 = Kit.ships * t := by layout_close
  rw [h2]
  refine ⟨by layout_close, ⟨t + 20 * G.k - 65 - 983 * (z : ℕ), by layout_close⟩⟩

/-- The straight copy's corners: `SW` below the fork, `WN` at the column `xt`. -/
def sLegs (G : TokenReturn.Geo) (z : Fin 3) : List Polyline.Leg :=
  [⟨.SW, (Rs z, G.xf z)⟩, ⟨.WN, (Rs z, G.xt z)⟩]
/-- The branch's corner: `ES` at the column `xc`. -/
def bLegs (G : TokenReturn.Geo) (z : Fin 3) : List Polyline.Leg := [⟨.ES, (Rf z + 71, xc G z)⟩]
def sp₀ (G : TokenReturn.Geo) (z : Fin 3) : Port := ⟨.south, (Rf z + 240, G.xf z), 0⟩
def sF (G : TokenReturn.Geo) (z : Fin 3) : Port := ⟨.north, (Bz z + 30, G.xt z), 0⟩
def bp₀ (G : TokenReturn.Geo) (z : Fin 3) : Port := ⟨.east, (Rf z + 71, G.xf z + 116), 2⟩
def bF (G : TokenReturn.Geo) (z : Fin 3) : Port := ⟨.south, (Az z - 30, xc G z), 0⟩

/-- The straight copy's bodies. -/
def sTiles (G : TokenReturn.Geo) (z : Fin 3) : List BoundingBox :=
  Polyline.tiles (Polyline.ray (sF G z)) (sLegs G z)
/-- The branch's bodies. -/
def bTiles (G : TokenReturn.Geo) (z : Fin 3) : List BoundingBox :=
  Polyline.tiles (Polyline.ray (bF G z)) (bLegs G z)

end Geo

open Geo

attribute [layout] sLegs bLegs sp₀ sF bp₀ bF sTiles bTiles Rf Rs xc Bz Az TokenReturn.Geo.xf
  TokenReturn.Geo.xt
attribute [layout] nd TokenReturn.Geo.Prow forkS_inp forkS_out0 forkS_out1 forkS_tight forkS_procs

/-- The straight copy's side of the tree. -/
def sideS : List BoundingBox :=
  [⟨Rf z + 200, Rs z + 100, G.xt z - 60, G.xf z + 100⟩, ⟨Bz z - 10, Rs z - 60, G.xt z - 6, G.xt z + 6⟩]

/-- The branch's side of the tree. -/
def sideB : List BoundingBox :=
  [⟨Rf z - 79, Rf z + 180, G.xf z + 99, xc G z + 141⟩, ⟨Rf z + 130, Az z + 10, xc G z - 6, xc G z + 6⟩]

/-- The coarse envelope of tree `z`: descent, fork, the straight copy's side, the branch's. -/
def coarse : List BoundingBox :=
  ⟨G.Prow z - 3, Rf z - 20, G.xf z - 6, G.xf z + 3⟩ :: ⟨Rf z - 63, Rf z + 222, G.xf z - 80, G.xf z + 150⟩ ::
    (sideS G z ++ sideB G z)

/-- **The straight copy**, by the polyline theorem. -/
theorem stSpec : LaneSpec (sp₀ G z) ⟨.north, (Bz z, G.xt z), 0⟩ (treeLat + treeLatStep * (z : ℕ))
    (sTiles G z) (sideS G z) :=
  Polyline.laneSpec (Polyline.ray (sF G z)) _ (sLegs G z) (by layout_close [sideS])

/-- **The branch**, by the polyline theorem. -/
theorem brSpec : LaneSpec (bp₀ G z) ⟨.south, (Az z, xc G z), 0⟩ (treeLat + treeLatStep * (z : ℕ))
    (bTiles G z) (sideB G z) :=
  Polyline.laneSpec (Polyline.ray (bF G z)) _ (bLegs G z) (by layout_close [sideB])

def stD : Piece := (stSpec G z).piece
def brD : Piece := (brSpec G z).piece

def bothSpec : ParSpec (stD G z).g (brD G z).g where
  hlat := by erw [(stSpec G z).latency, (brSpec G z).latency]
  sep_bodies := BoxesSep.of_covered (stD G z).hT (brD G z).hT
    (BoxesSep.of_covered (stSpec G z).T (brSpec G z).T (by layout_close))
  sep_proc := BoxesSep.of_covered ((stD G z).hP.trans (stSpec G z).P)
    ((brD G z).hP.trans (brSpec G z).P) (by layout_close [sideS, sideB])

/-- The two copies. -/
def both : LGate 2 2 := (stD G z).g.par (brD G z).g (bothSpec G z)

/-- The fork of tree `z`. -/
def fk : LGate 1 2 := forkS.translate (Rf z, G.xf z + 71)

/-- The bodies of the copies. -/
def bothT : List BoundingBox := sTiles G z ++ bTiles G z

lemma both_tight : Covered (both G z).tight (bothT G z) :=
  par_tight_covered _ ((stD G z).hT.trans (stSpec G z).T) ((brD G z).hT.trans (brSpec G z).T)

lemma both_procs : Covered (both G z).procs (sideS G z ++ sideB G z) :=
  par_procs_covered _ ((stD G z).hP.trans (stSpec G z).P) ((brD G z).hP.trans (brSpec G z).P)

lemma both_latency : (both G z).latency = treeLat + treeLatStep * (z : ℕ) := (stSpec G z).latency

lemma both_period : (both G z).period ∣ Kit.period := Nat.lcm_dvd (stD G z).hper (brD G z).hper

lemma fk_facts : BoxesSep (fk G z).procs (bothT G z) ∧ BoxesSep (fk G z).tight (bothT G z) ∧
    BoxesSep (fk G z).tight (sideS G z ++ sideB G z) ∧
    (∀ j, BoxesSep (fk G z).tight [((fk G z).out j).corridor Kit.ships]) ∧
    (∀ j, BoxesSep [((fk G z).out j).corridor Kit.ships] (bothT G z)) ∧
    BoxSep (((fk G z).out 0).corridor Kit.ships) (((fk G z).out 1).corridor Kit.ships) := by
  have e0 : (fk G z).out 0 = ⟨.south, (Rf z + 210, G.xf z), 0⟩ := by
    simp only [fk, LGate.translate_out, forkS_out0, Port.translate, Prod.mk_add_mk, Port.mk.injEq,
      true_and, and_true, Prod.mk.injEq]; layout_close
  have e1 : (fk G z).out 1 = ⟨.east, (Rf z + 71, G.xf z + 86), 2⟩ := by
    simp only [fk, LGate.translate_out, forkS_out1, Port.translate, Prod.mk_add_mk, Port.mk.injEq,
      true_and, and_true, Prod.mk.injEq]; layout_close
  have hj : ∀ P : Fin 2 → Prop, P 0 → P 1 → ∀ j, P j := fun P h0 h1 j => by
    fin_cases j; exacts [h0, h1]
  refine ⟨?_, ?_, ?_, hj _ ?_ ?_, hj _ ?_ ?_, ?_⟩
  all_goals (try rw [e0]); all_goals (try rw [e1])
  all_goals (try simp only [fk, bothT, sideS, sideB])
  all_goals layout_close

lemma fk_period : (fk G z).period = Kit.period := rfl
lemma fk_latency : (fk G z).latency = 480 := rfl

lemma fk_wire (j : Fin 2) : ((fk G z).out j).advance Kit.ships = (both G z).inp j := by
  fin_cases j
  · show _ = (stD G z).g.inp 0
    erw [(stSpec G z).inp]
    layout_close [fk, LGate.translate_out, forkS_out0, Fin.zero_eta]
  · show _ = (brD G z).g.inp 0
    erw [(brSpec G z).inp]
    layout_close [fk, LGate.translate_out, Fin.mk_one, forkS_out1]

def coreSpec : SeqSpec (fk G z) (both G z) where
  M := Kit.ships
  wire := fk_wire G z
  div₂₁ := (both_period G z).trans (by rw [fk_latency]; norm_num)
  div₁M := by rw [fk_period]; exact ⟨1, rfl⟩
  div₂M := (both_period G z).trans (by norm_num)
  div₁₂ := by rw [fk_period, both_latency]; exact ⟨55 + 983 * (z : ℕ), by simp only [consts]; ring⟩
  sep_bodies := BoxesSep.of_covered (Covered.refl _) (both_tight G z) (fk_facts G z).2.1
  sep_proc₁ := BoxesSep.of_covered (Covered.refl _) (both_tight G z) (fk_facts G z).1
  sep_proc₂ := BoxesSep.of_covered (Covered.refl _) (both_procs G z) (fk_facts G z).2.2.1
  sep_w₁ := (fk_facts G z).2.2.2.1
  sep_w₂ j := BoxesSep.of_covered (Covered.refl _) (both_tight G z) ((fk_facts G z).2.2.2.2.1 j)
  sep_ww := BoxSep.fin2 (fk_facts G z).2.2.2.2.2

/-- The fork and the two copies. -/
def core : LGate 1 2 := (fk G z).seq (both G z) (coreSpec G z)

/-- The descent from `P_z` to the fork. -/
def desc : LGate 1 1 := LGate.rayL ⟨.south, (G.Prow z, G.xf z), 0⟩ (nd G z) (by have := (nd_ok G z).1; (simp only [consts] at *; omega))

/-- The bodies of the tree. -/
def treeT : List BoundingBox := (fk G z).tight ++ bothT G z

lemma core_tight : Covered (core G z).tight (treeT G z) :=
  seq_tight_covered _ (Covered.refl _) (both_tight G z)

lemma desc_facts : BoxesSep [(⟨.south, (G.Prow z, G.xf z), 0⟩ : Port).corridor (nd G z)] (treeT G z) ∧
    BoxesSep [((⟨.south, (G.Prow z, G.xf z), 0⟩ : Port).advance (nd G z)).corridor Kit.ships] (treeT G z) ∧
    ((⟨.south, (G.Prow z, G.xf z), 0⟩ : Port).advance (nd G z)).advance Kit.ships = (core G z).inp 0 := by
  refine ⟨by layout_close [treeT, fk, bothT], by layout_close [treeT, fk, bothT], ?_⟩
  simp only [core, LGate.seq_inp, fk]; simp only [layout]; layout_close

lemma core_period : (core G z).period ∣ Kit.period := by
  rw [core, seq_period]; exact Nat.lcm_dvd (by rw [fk_period]) (both_period G z)

def treeSpec : SeqSpec (desc G z) (core G z) where
  M := Kit.ships
  wire j := by obtain rfl : j = 0 := Subsingleton.elim _ _; exact (desc_facts G z).2.2
  div₂₁ := by
    show (core G z).period ∣ 4 * nd G z
    obtain ⟨t, ht⟩ := (nd_ok G z).2
    exact (core_period G z).trans ⟨t, by (simp only [consts] at *; omega)⟩
  div₂M := (core_period G z).trans (by norm_num)
  sep_bodies := fun _ hb => by simp [desc, LGate.rayL] at hb
  sep_proc₁ := by
    show BoxesSep [_] _
    exact BoxesSep.of_covered (Covered.refl _) (core_tight G z) (desc_facts G z).1
  sep_proc₂ := fun _ hb => by simp [desc, LGate.rayL] at hb
  sep_w₁ j := fun _ hb => by simp [desc, LGate.rayL] at hb
  sep_w₂ j := by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact BoxesSep.of_covered (Covered.refl _) (core_tight G z) (desc_facts G z).2.1

/-- **Tree `z`**: from `P_z` (south, lag 0) to `B_z` (north, lag 0) and `A_z` (south, lag 0). -/
def tree : LGate 1 2 := (desc G z).seq (core G z) (treeSpec G z)

lemma tree_inp : (tree G z).inp 0 = ⟨.south, (G.Prow z, G.xf z), 0⟩ := rfl

lemma tree_out : (tree G z).out = ![⟨.north, (Bz z, G.xt z), 0⟩, ⟨.south, (Az z, xc G z), 0⟩] := by
  show (both G z).out = _
  funext j; fin_cases j
  exacts [(stSpec G z).out, (brSpec G z).out]

lemma tree_latency : (tree G z).latency = 2 * G.xo + 1200 * G.k := by
  have h1 : (treeSpec G z).M = 15 := rfl
  have h2 : (coreSpec G z).M = 15 := rfl
  have h3 : (desc G z).latency = 4 * nd G z := rfl
  rw [tree, LGate.seq_latency, h1, h3, core, LGate.seq_latency, h2, fk_latency, both_latency]
  unfold nd; layout_close

lemma tree_period : (tree G z).period ∣ Kit.period := by
  rw [tree, seq_period, core, seq_period]
  exact Nat.lcm_dvd (by simp [desc, LGate.rayL]) (core_period G z)

lemma tree_fn (x : Fin 1 → Bool) : (tree G z).fn x = fun _ => x 0 := by
  funext j
  simp only [tree, core, seq_fn, both, par_fn, fk, (stD G z).hfn, (brD G z).hfn]
  fin_cases j <;> rfl

lemma tree_tight : Covered (tree G z).tight (treeT G z) := by
  have := seq_tight_covered (treeSpec G z) (T₁ := []) (fun _ hb => by simp [desc, LGate.rayL] at hb)
    (core_tight G z)
  simpa using this

lemma tree_procs_parts : Covered [(⟨.south, (G.Prow z, G.xf z), 0⟩ : Port).corridor (nd G z),
      ((⟨.south, (G.Prow z, G.xf z), 0⟩ : Port).advance (nd G z)).corridor Kit.ships] (coarse G z) ∧
    Covered (treeT G z) (coarse G z) ∧ Covered (fk G z).procs (coarse G z) ∧
    Covered [((fk G z).out 0).corridor Kit.ships, ((fk G z).out 1).corridor Kit.ships] (coarse G z) ∧
    Covered (sideS G z ++ sideB G z) (coarse G z) := by
  layout_close [treeT, fk, bothT, sideS, sideB, coarse]

lemma tree_procs : Covered (tree G z).procs (coarse G z) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := tree_procs_parts G z
  have hfk : Covered (fk G z).tight (coarse G z) := fun b hb => h₂ b (List.mem_append_left _ hb)
  have hbT : Covered (bothT G z) (coarse G z) := fun b hb => h₂ b (List.mem_append_right _ hb)
  have hM : (coreSpec G z).M = 15 := rfl
  have hc : Covered (core G z).procs (coarse G z) := by
    have := seq_procs_covered (coreSpec G z) (Covered.refl _) h₃ (both_tight G z) (both_procs G z)
      (C := coarse G z) (fun j => by
        rw [hM]
        fin_cases j <;> exact fun b hb => h₄ b (by simp only [List.mem_singleton] at hb; simp [hb]))
    exact this.trans (Covered.append (Covered.append (Covered.append
      (Covered.append (Covered.refl _) hfk) (Covered.refl _)) hbT) h₅)
  have hN : (treeSpec G z).M = 15 := rfl
  have := seq_procs_covered (treeSpec G z) (T₁ := []) (P₁ := coarse G z) (C := coarse G z)
    (fun _ hb => by simp [desc, LGate.rayL] at hb)
    (fun b hb => h₁ b (by simp only [desc, LGate.rayL, List.mem_singleton, LGate.free_inp, LGate.free_out, LGate.free_procs, LGate.free_latency, LGate.free_tight, LGate.free_fn] at hb; simp [hb]))
    (core_tight G z) hc (fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [hN]
      exact fun b hb => h₁ b (by
        simp only [List.mem_singleton] at hb
        simp [hb, desc, LGate.rayL]))
  exact this.trans (Covered.append (Covered.append (Covered.append
    (Covered.append (Covered.refl _) (fun _ hb => by simp at hb)) (Covered.refl _)) h₂)
    (Covered.refl _))

end OddTree
