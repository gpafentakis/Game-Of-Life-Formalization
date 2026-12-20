import GameOfLifeFormalization.Hardware.KitTiles
import GameOfLifeFormalization.Hardware.TokenReturn

noncomputable section

/-!
# The token trees

Zone `z`'s token arrives at `P_z = (Prow, xf)` heading south at lag 3. Tree `z` takes it to a fork
at `(Rf − 30, xf)`, `Rf = forkRow + rowStep z`: the straight copy (lag 3) goes `SW`, west, `WN` at
column `xt`, north to `B_z = (−2058 + 1800 z, xt)`; the branch (lag 1) goes east, `ES` at `xc = xo +
3600 − 300 z`, south to `A_z = (−1961 + 45180 z, xc)`. Both take `treeLat + treeLatStep z`; the
whole tree takes the controller's latency `2 xo + 840 k`.
-/

set_option linter.unusedVariables false

namespace OddTree

open LGate LGate.Piece Loop Route

/-- The fork turned for the tree: input south, straight copy south, branch east. -/
def forkS : LGate 1 2 := forkLGate.rotate.rotate.rotate

def forkSpec3 : forkS.DelaySpec 3 where
  Mk := 1
  in_pair := by decide
  out_pair := by decide

/-- The tree's fork, three generations later (lags 3, 3, 1). -/
def forkD : LGate 1 2 := forkS.delay 3 forkSpec3

lemma forkD_inp : forkD.inp 0 = ⟨.south, (-30, -71), 3⟩ := rfl
lemma forkD_out0 : forkD.out 0 = ⟨.south, (210, -71), 3⟩ := rfl
lemma forkD_out1 : forkD.out 1 = ⟨.east, (71, 17), 1⟩ := rfl
lemma forkD_tight : forkD.tight = [⟨2, 103, -148, -15⟩] := rfl
lemma forkD_procs : forkD.procs =
    [⟨-33, 217, -151, 23⟩, ⟨2, 103, -148, -15⟩, ⟨210, 219, -75, -70⟩, ⟨70, 75, 15, 28⟩] := rfl

/-- The row of the first fork, apart from the zone spacing. -/
@[consts] def forkRow : ℤ := -2157
/-- The latency of a tree's routes for zone 0, and what each further zone adds. -/
@[consts] def treeLat : ℕ := 2040
@[consts] def treeLatStep : ℕ := 43980

variable (G : TokenReturn.Geo) (z : Fin 3)

namespace Geo

def zz (z : Fin 3) : ℤ := ((z : ℕ) : ℤ)
def Rf (z : Fin 3) : ℤ := forkRow + TokenReturn.rowStep * zz z
def xc (G : TokenReturn.Geo) (z : Fin 3) : ℤ := G.xo + 3600 - 300 * zz z
def Bz (z : Fin 3) : ℤ := -2058 + 1800 * zz z
def Az (z : Fin 3) : ℤ := -1961 + 45180 * zz z
def nd (G : TokenReturn.Geo) (z : Fin 3) : ℕ := G.xo / 2 + 210 * G.k - 660 - 10995 * (z : ℕ)

lemma nd_ok (G : TokenReturn.Geo) (z : Fin 3) : Kit.ships ≤ nd G z ∧ Kit.ships ∣ nd G z := by
  obtain ⟨t, ht⟩ := G.hxo
  unfold nd
  have h2 : G.xo / 2 = Kit.ships * t := by layout_close
  rw [h2]
  refine ⟨by layout_close, ⟨t + 14 * G.k - 44 - 733 * (z : ℕ), by layout_close⟩⟩

/-- The straight copy's corners: `SW` below the fork, `WN` at the column `xt`. -/
def sLegs (G : TokenReturn.Geo) (z : Fin 3) : List Polyline.Leg :=
  [⟨.SW, (Rf z + 374, G.xf z)⟩, ⟨.WN, (Rf z + 374, G.xt z)⟩]
/-- The branch's corner: `ES` at the column `xc`. -/
def bLegs (G : TokenReturn.Geo) (z : Fin 3) : List Polyline.Leg := [⟨.ES, (Rf z + 71, xc G z)⟩]

def sp₀ (G : TokenReturn.Geo) (z : Fin 3) : Port := ⟨.south, (Rf z + 240, G.xf z), 0⟩
def sF (G : TokenReturn.Geo) (z : Fin 3) : Port := ⟨.north, (Bz z + 30, G.xt z), 0⟩
def bp₀ (G : TokenReturn.Geo) (z : Fin 3) : Port := ⟨.east, (Rf z + 71, G.xf z + 118), 0⟩
def bF (G : TokenReturn.Geo) (z : Fin 3) : Port := ⟨.south, (Az z - 30, xc G z), 0⟩

/-- The straight copy's bodies. -/
def sTiles (G : TokenReturn.Geo) (z : Fin 3) : List BoundingBox :=
  Polyline.tiles (Polyline.ray (sF G z)) (sLegs G z)
/-- The branch's bodies. -/
def bTiles (G : TokenReturn.Geo) (z : Fin 3) : List BoundingBox :=
  Polyline.tiles (Polyline.ray (bF G z)) (bLegs G z)

end Geo

open Geo

attribute [layout] sLegs bLegs sp₀ sF bp₀ bF sTiles bTiles Rf xc Bz Az zz TokenReturn.Geo.xf TokenReturn.Geo.xt
  TokenReturn.Geo.zz

attribute [layout] nd TokenReturn.Geo.Prow forkD_inp forkD_out0 forkD_out1 forkD_tight forkD_procs

/-- The coarse envelope of tree `z`: descent, fork, straight turns, climb, branch, its descent. -/
def coarse : List BoundingBox :=
  let Rf := Rf z; let xf := G.xf z; let xt := G.xt z; let xc := xc G z
  [⟨G.Prow z - 3, Rf - 20, xf - 6, xf + 3⟩, ⟨Rf - 63, Rf + 222, xf - 80, xf + 150⟩,
   ⟨Rf + 200, Rf + 449, xt - 141, xf + 75⟩, ⟨Bz z - 10, Rf + 309, xt - 6, xt + 6⟩,
   ⟨Rf - 79, Rf + 180, xf + 99, xc + 141⟩, ⟨Rf + 130, Az z + 10, xc - 6, xc + 6⟩]

/-- The straight copy's side of the tree. -/
def sideS : List BoundingBox :=
  [⟨Rf z + 205, Rf z + 449, G.xt z - 141, G.xf z + 75⟩, ⟨Bz z - 10, Rf z + 309, G.xt z - 6, G.xt z + 6⟩]
/-- The branch's side of the tree. -/
def sideB : List BoundingBox :=
  [⟨Rf z - 79, Rf z + 180, G.xf z + 99, xc G z + 141⟩, ⟨Rf z + 130, Az z + 10, xc G z - 6, xc G z + 6⟩]

/-- **The straight copy at lag 0**, by the polyline theorem. -/
theorem sSpec : LaneSpec (sp₀ G z) ⟨.north, (Bz z, G.xt z), 0⟩ (treeLat + treeLatStep * (z : ℕ))
    (sTiles G z) (sideS G z) :=
  Polyline.laneSpec (Polyline.ray (sF G z)) _ (sLegs G z) (by layout_close [sideS])

/-- **The branch at lag 0**, by the polyline theorem. -/
theorem bSpec : LaneSpec (bp₀ G z) ⟨.south, (Az z, xc G z), 0⟩ (treeLat + treeLatStep * (z : ℕ))
    (bTiles G z) (sideB G z) :=
  Polyline.laneSpec (Polyline.ray (bF G z)) _ (bLegs G z) (by layout_close [sideB])

/-- **The straight copy**, at lag 3. -/
theorem stSpec : LaneSpec ⟨.south, (Rf z + 240, G.xf z), 3⟩ ⟨.north, (Bz z, G.xt z), 3⟩
    (treeLat + treeLatStep * (z : ℕ)) (sTiles G z) (sideS G z) :=
  (sSpec G z).delay 3 (by layout_close [sideS]) (by layout_close [sideS])

/-- **The branch**, at lag 1. -/
theorem brSpec : LaneSpec ⟨.east, (Rf z + 71, G.xf z + 118), 1⟩ ⟨.south, (Az z, xc G z), 1⟩
    (treeLat + treeLatStep * (z : ℕ)) (bTiles G z) (sideB G z) :=
  (bSpec G z).delay 1 (by layout_close [sideB]) (by layout_close [sideB])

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
def fk : LGate 1 2 := forkD.translate (Rf z, G.xf z + 71)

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
  have e0 : (fk G z).out 0 = ⟨.south, (Rf z + 210, G.xf z), 3⟩ := by
    simp only [fk, LGate.translate_out, forkD_out0, Port.translate, Prod.mk_add_mk, Port.mk.injEq,
      true_and, and_true, Prod.mk.injEq]; layout_close
  have e1 : (fk G z).out 1 = ⟨.east, (Rf z + 71, G.xf z + 88), 1⟩ := by
    simp only [fk, LGate.translate_out, forkD_out1, Port.translate, Prod.mk_add_mk, Port.mk.injEq,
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
    layout_close [fk, LGate.translate_out, forkD_out0, Fin.zero_eta]
  · show _ = (brD G z).g.inp 0
    erw [(brSpec G z).inp]
    layout_close [fk, LGate.translate_out, Fin.mk_one, forkD_out1]

def coreSpec : SeqSpec (fk G z) (both G z) where
  M := Kit.ships
  wire := fk_wire G z
  div₂₁ := (both_period G z).trans (by rw [fk_latency]; norm_num)
  div₁M := by rw [fk_period]; exact ⟨1, rfl⟩
  div₂M := (both_period G z).trans (by norm_num)
  div₁₂ := by rw [fk_period, both_latency]; exact ⟨34 + 733 * (z : ℕ), by simp only [consts]; ring⟩
  sep_bodies := BoxesSep.of_covered (Covered.refl _) (both_tight G z) (fk_facts G z).2.1
  sep_proc₁ := BoxesSep.of_covered (Covered.refl _) (both_tight G z) (fk_facts G z).1
  sep_proc₂ := BoxesSep.of_covered (Covered.refl _) (both_procs G z) (fk_facts G z).2.2.1
  sep_w₁ := (fk_facts G z).2.2.2.1
  sep_w₂ j := BoxesSep.of_covered (Covered.refl _) (both_tight G z) ((fk_facts G z).2.2.2.2.1 j)
  sep_ww := BoxSep.fin2 (fk_facts G z).2.2.2.2.2

/-- The fork and the two copies. -/
def core : LGate 1 2 := (fk G z).seq (both G z) (coreSpec G z)

/-- The descent from `P_z` to the fork. -/
def desc : LGate 1 1 := LGate.rayL ⟨.south, (G.Prow z, G.xf z), 3⟩ (nd G z) (by have := (nd_ok G z).1; (simp only [consts] at *; omega))

/-- The bodies of the tree. -/
def treeT : List BoundingBox := (fk G z).tight ++ bothT G z

lemma core_tight : Covered (core G z).tight (treeT G z) :=
  seq_tight_covered _ (Covered.refl _) (both_tight G z)

lemma desc_facts : BoxesSep [(⟨.south, (G.Prow z, G.xf z), 3⟩ : Port).corridor (nd G z)] (treeT G z) ∧
    BoxesSep [((⟨.south, (G.Prow z, G.xf z), 3⟩ : Port).advance (nd G z)).corridor Kit.ships] (treeT G z) ∧
    ((⟨.south, (G.Prow z, G.xf z), 3⟩ : Port).advance (nd G z)).advance Kit.ships = (core G z).inp 0 := by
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

/-- **Tree `z`**: from `P_z` (south, lag 3) to `B_z` (north, lag 3) and `A_z` (south, lag 1). -/
def tree : LGate 1 2 := (desc G z).seq (core G z) (treeSpec G z)

lemma tree_inp : (tree G z).inp 0 = ⟨.south, (G.Prow z, G.xf z), 3⟩ := rfl

lemma tree_out : (tree G z).out = ![⟨.north, (Bz z, G.xt z), 3⟩, ⟨.south, (Az z, xc G z), 1⟩] := by
  show (both G z).out = _
  funext j; fin_cases j
  exacts [(stSpec G z).out, (brSpec G z).out]

lemma tree_latency : (tree G z).latency = 2 * G.xo + 840 * G.k := by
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

lemma tree_procs_parts : Covered [(⟨.south, (G.Prow z, G.xf z), 3⟩ : Port).corridor (nd G z),
      ((⟨.south, (G.Prow z, G.xf z), 3⟩ : Port).advance (nd G z)).corridor Kit.ships] (coarse G z) ∧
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
