import GameOfLifeFormalization.Hardware.Comb
import GameOfLifeFormalization.Hardware.Frame
import GameOfLifeFormalization.Hardware.KitTiles
import GameOfLifeFormalization.Hardware.ZoneData
import GameOfLifeFormalization.Hardware.ZoneStage

noncomputable section

/-!
# The zone module

The core takes 40 signals (13 gated, 26 clock and cleaner at odd lag, the probe) from 15 east lanes
at the cut `cs`: 14 gated lanes (`ZoneData.gated`) and one token lane, which runs over the top to a
comb of 26 forks going south (`LGate.comb`, one fork translated) ending in a sink; fork `k` feeds
clock lane `k`, a `Feed` lane in the half-turned frame. Everything is assembled from the generic
theorems; the concrete facts are box separations and port equalities, each a `decide`.
-/

namespace ZoneModule

open LGate Feed ZoneData BoundingBox Device

/-- The core's geometry. -/
def G₀ : ZoneCore.Geo where
  σ₀ := -900
  D := 846
  M := 11160
  hσ := by norm_num
  hD := by norm_num
  hC := by norm_num
  hM := by norm_num

/-- The fork turned for the comb: input south, trunk south, branch west. -/
def forkR : LGate 1 2 := forkLGate.reflect.rotate.rotate.rotate

def forkSpec : forkR.DelaySpec 3 where
  Mk := 1
  in_pair := by decide
  out_pair := by decide

/-- The comb's fork, three generations later (lags 1, 1, 3). -/
def forkC : LGate 1 2 := forkR.delay 3 forkSpec

/-- Fork `k` of the comb, from the bottom. -/
def fork (k : ℕ) : LGate 1 2 := forkC.translate (ZoneData.forkA - 420 * k, ZoneData.forkB)

def sinkR : LGate 1 0 := sinkGate.rotate.rotate.rotate

def sinkSpec : sinkR.DelaySpec 1 where
  Mk := 1
  in_pair := by decide
  out_body i := i.elim0
  out_pair i := i.elim0

/-- The sink at the bottom of the trunk, kept until the clock lanes' base latency. -/
def sink : LGate 1 0 := ((sinkR.delay 1 sinkSpec).translate sinkT).extend0 sinkExt

/-- Clock lane `k` (the default is never used). -/
def lane (k : ℕ) : LaneData := clocks.getD k tok

noncomputable def ℓ (k : ℕ) : LGate 1 1 := (lane k).g2
def LT (k : ℕ) : List BoundingBox := LaneData.rot2 (lane k).T
def LP (k : ℕ) : List BoundingBox := LaneData.rot2 (lane k).P
/-- The input of clock lane `k`. -/
def lanePort (k : ℕ) : Port :=
  ((⟨.east, ((lane k).ρ, (lane k).cs), 0⟩ : Port).later (lane k).k).rotate.rotate

/-- The facts fork `k` needs, decidable. -/
def StepFacts (k : ℕ) : Prop :=
  ((fork k).out 0).advance 90 = combInp fork sink k ∧
  ((fork k).out 1).advance 90 = lanePort k ∧
  (lane k).C = combLat fork sink 90 k ∧
  BoxesSep (fork k).tight (combT fork sink LT k ++ LT k) ∧
  BoxesSep (fork k).procs (combT fork sink LT k ++ LT k) ∧
  BoxesSep (fork k).tight (combP fork sink 90 LT LP k ++ LP k) ∧
  BoxesSep (fork k).tight (combCors fork 90 k) ∧
  BoxesSep (combCors fork 90 k) (combT fork sink LT k ++ LT k) ∧
  BoxSep (((fork k).out 0).corridor 90) (((fork k).out 1).corridor 90) ∧
  BoxesSep (combT fork sink LT k) (LT k) ∧
  BoxesSep (combP fork sink 90 LT LP k) (LP k)

instance (k : ℕ) : Decidable (StepFacts k) := by unfold StepFacts; infer_instance

lemma combStep {k : ℕ} (h : StepFacts k) : CombStep fork ℓ sink 90 LT LP k where
  w₀ := h.1
  w₁ := by rw [h.2.1]; exact ((lane k).g2_inp).symm
  lat := by rw [← h.2.2.1]; exact (lane k).latency
  s₁ := h.2.2.2.1
  s₂ := h.2.2.2.2.1
  s₃ := h.2.2.2.2.2.1
  s₄ := h.2.2.2.2.2.2.1
  s₅ := h.2.2.2.2.2.2.2.1
  s₆ := h.2.2.2.2.2.2.2.2.1
  p₁ := h.2.2.2.2.2.2.2.2.2.1
  p₂ := h.2.2.2.2.2.2.2.2.2.2


/-- **The comb**: 26 forks and a sink; output `j` is clock lane `j`. -/
noncomputable def combG : {g : LGate 1 26 // IsComb fork ℓ sink 90 LT LP 26 g ∧ Kit.period ∣ g.latency} :=
  comb (f := fork) (ℓ := ℓ) (s := sink) (M := 90) (LT := LT) (LP := LP) 26 (by norm_num)
    (by norm_num)
    (fun k => ⟨by change forkFn = _; funext x j; fin_cases j <;> rfl,
      by change Kit.period ∣ Kit.period; norm_num, by change Kit.period ∣ 480; norm_num⟩)
    (by decide)
    (fun k => ⟨(lane k).fn, (lane k).period, Feed.LaneData.covered_rot2 (lane k).tight, Feed.LaneData.covered_rot2 (lane k).procs⟩)
    (fun k hk => combStep ((by decide +kernel : ∀ k < 26, StepFacts k) k hk)) 26 le_rfl

/-- The wire from the token lane into the comb. -/
def tokCor : BoundingBox := (tok.Q.later tok.k).corridor Kit.ships

lemma tokFacts :
    (tok.Q.later tok.k).advance Kit.ships = combInp fork sink 26 ∧
    BoxesSep tok.T (combT fork sink LT 26) ∧ BoxesSep tok.P (combT fork sink LT 26) ∧
    BoxesSep tok.T (combP fork sink 90 LT LP 26) ∧ BoxesSep tok.T [tokCor] ∧
    BoxesSep [tokCor] (combT fork sink LT 26) := by decide +kernel

lemma tok_cor : (tok.g.out 0).corridor Kit.ships = tokCor := by rw [tok.out]; rfl

noncomputable def tokSpec : SeqSpec tok.g combG.1 where
  M := Kit.ships
  wire j := by
    fin_cases j
    change (tok.g.out 0).advance Kit.ships = combG.1.inp 0
    rw [tok.out, combG.2.1.inp]; exact tokFacts.1
  div₂₁ := by rw [tok.latency]; exact dvd_trans combG.2.1.period tok.period_dvd_C
  div₁M := dvd_trans tok.period (by norm_num)
  div₂M := dvd_trans combG.2.1.period (by norm_num)
  div₁₂ := dvd_trans tok.period combG.2.2
  sep_bodies := BoxesSep.of_covered tok.tight combG.2.1.tight tokFacts.2.1
  sep_proc₁ := BoxesSep.of_covered tok.procs combG.2.1.tight tokFacts.2.2.1
  sep_proc₂ := BoxesSep.of_covered tok.tight combG.2.1.procs tokFacts.2.2.2.1
  sep_w₁ j := by
    rw [Fin.fin_one_eq_zero j, tok_cor]
    exact BoxesSep.of_covered tok.tight (Covered.refl _) tokFacts.2.2.2.2.1
  sep_w₂ j := by
    rw [Fin.fin_one_eq_zero j, tok_cor]
    exact BoxesSep.of_covered (Covered.refl _) combG.2.1.tight tokFacts.2.2.2.2.2

/-- The token lane into the comb: one input, the 26 clock pulses. -/
noncomputable def tc : LGate 1 26 := tok.g.seq combG.1 tokSpec

def tcT : List BoundingBox := tok.T ++ combT fork sink LT 26
def tcP : List BoundingBox := tok.P ++ tok.T ++ [tokCor] ++ combT fork sink LT 26 ++
  combP fork sink 90 LT LP 26

lemma tc_tight : Covered tc.tight tcT := seq_tight_covered _ tok.tight combG.2.1.tight
lemma tc_procs : Covered tc.procs tcP :=
  seq_procs_covered _ tok.tight tok.procs combG.2.1.tight combG.2.1.procs fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    intro b hb
    rw [List.mem_singleton] at hb; subst hb
    refine ⟨tokCor, List.mem_singleton_self _, ?_⟩
    rw [show ((tok.g.out 0).corridor tokSpec.M) = tokCor by rw [tok.out]; rfl]
    unfold BoundingBox.Sub; omega

lemma gatedFacts : (∀ i, (gated i).C = Frame.feedLatency) ∧
    ∀ i j : Fin 14, i < j → BoxesSep (gated i).P (gated j).P := by decide +kernel

/-- The 14 gated lanes side by side. -/
noncomputable def bus : {G : LGate 14 14 // IsBus (fun i => (gated i).g) (fun i => (gated i).T)
    (fun i => (gated i).P) Frame.feedLatency G} :=
  lanes 14 (fun i => (gated i).g) (fun i => (gated i).T) (fun i => (gated i).P) Frame.feedLatency
    (fun i => by rw [(gated i).latency, gatedFacts.1 i]) (fun i => (gated i).fn)
    (fun i => (gated i).period) (fun i => ⟨(gated i).tight.trans (gated i).T_P, (gated i).procs⟩)
    (fun i => (gated i).tight) gatedFacts.2

def gT : List BoundingBox := (List.finRange 14).flatMap fun i => (gated i).T
def gP : List BoundingBox := (List.finRange 14).flatMap fun i => (gated i).P

lemma parFacts : Frame.feedLatency = tok.C + 4 * Kit.ships + combLat fork sink 90 26 ∧
    BoxesSep gT tcT ∧ BoxesSep gP tcP := by decide +kernel

noncomputable def parSpec : ParSpec bus.1 tc where
  hlat := by
    rw [bus.2.latency]
    change Frame.feedLatency = tok.g.latency + 4 * Kit.ships + combG.1.latency
    rw [tok.latency, combG.2.1.latency]; exact parFacts.1
  sep_bodies := BoxesSep.of_covered bus.2.coveredT tc_tight parFacts.2.1
  sep_proc := BoxesSep.of_covered bus.2.coveredP tc_procs parFacts.2.2

/-- **The local gate of a zone**: the 15 lanes in, the core's 40 signals out
    (gated lanes first, then the clock lanes in comb order). -/
noncomputable def loc : LGate 15 40 := bus.1.par tc parSpec

def ZT : List BoundingBox := gT ++ tcT
def ZP : List BoundingBox := gP ++ tcP

/-- The outputs of `loc`, as data. -/
def outPort (j : Fin 40) : Port :=
  if h : (j : ℕ) < 14 then (gated ⟨j, h⟩).Q.later (gated ⟨j, h⟩).k
  else ((lane (j - 14)).Q.later (lane (j - 14)).k).rotate.rotate

lemma loc_out (j : Fin 40) : loc.out j = outPort j := by
  refine Fin.addCases (m := 14) (n := 26) (fun i => ?_) (fun i => ?_) j
  · change Fin.append bus.1.out tc.out (Fin.castAdd 26 i) = _
    rw [Fin.append_left, bus.2.out i, (gated i).out]
    simp [outPort, i.isLt]
  · change Fin.append bus.1.out tc.out (Fin.natAdd 14 i) = _
    rw [Fin.append_right]
    change combG.1.out i = _
    rw [combG.2.1.out i]
    change (lane i).g2.out 0 = _
    rw [(lane i).g2_out]
    simp [outPort]


/-- The order of the core's inputs. -/
noncomputable def perm : Equiv.Perm (Fin 40) := Equiv.ofBijective permTab (by decide)

lemma outFacts : (∀ c, outPort (permTab c) = G₀.inp c) ∧ (∀ b ∈ ZT, ZoneStage.FarProcs G₀ b) ∧
    (∀ b ∈ ZP, ZoneStage.FarRest G₀ b) := by decide +kernel

lemma loc_period : loc.period ∣ Kit.period := by
  unfold loc tc
  rw [par_period, seq_period]
  exact Nat.lcm_dvd bus.2.period (Nat.lcm_dvd tok.period combG.2.1.period)

lemma loc_perm_out : (loc.permOut perm).out = G₀.inp := funext fun c => by
  change loc.out (permTab c) = _
  rw [loc_out]; exact outFacts.1 c

/-- The inputs of a zone, as data: the 14 gated lanes, then the token lane. -/
def inPort (i : Fin 15) : Port :=
  if h : (i : ℕ) < 14 then
    (⟨.east, ((gated ⟨i, h⟩).ρ, (gated ⟨i, h⟩).cs), 0⟩ : Port).later (gated ⟨i, h⟩).k
  else (⟨.east, (tok.ρ, tok.cs), 0⟩ : Port).later tok.k


/-- The local gate copies lane `j < 14` and the token. -/
lemma loc_fn (x : Fin 15 → Bool) (j : Fin 40) :
    loc.fn x j = if h : (j : ℕ) < 14 then x ⟨j, by omega⟩ else x 14 := by
  unfold loc
  rw [par_fn, BFun.par, tc, seq_fn, Function.comp_apply, combG.2.1.fn, tok.fn, bus.2.fn]
  simp only [Fin.append_val, id]
  split_ifs <;> rfl

/-- The wiring of a zone feed: core input `c` reads lane `permTab c` if that is a gated lane,
    and the token otherwise (every clock ship is a copy of the token). -/
def feedFn : BFun 15 40 := fun x c =>
  if h : ((permTab c : Fin 40) : ℕ) < 14 then x ⟨permTab c, by omega⟩ else x 14

/-- **What a zone feed is**, and nothing of how it is built: the 15 lanes in at `inPort`,
    the core's 40 inputs out, wired by `feedFn`, every 60 generations, latency `Frame.feedLatency`,
    resting in `ZT` and working in `ZP`. The zone takes *some* feed with this spec. -/
structure FeedSpec (F : LGate 15 40) : Prop where
  inp : F.inp = inPort
  out : F.out = G₀.inp
  fn : F.fn = feedFn
  period : F.period ∣ Kit.period
  latency : F.latency = Frame.feedLatency
  tight : Covered F.tight ZT
  procs : Covered F.procs ZP

/-- A feed exists: the 14 gated lanes beside the token's comb, outputs reordered. -/
theorem feed_exists : ∃ F, FeedSpec F := by
  refine ⟨loc.permOut perm, ⟨funext fun i => ?_, loc_perm_out, funext fun x => funext fun c => ?_,
    loc_period, (by unfold loc; rw [par_latency]; exact bus.2.latency : loc.latency = _),
    par_tight_covered parSpec bus.2.coveredT tc_tight, par_procs_covered parSpec bus.2.coveredP tc_procs⟩⟩
  · change loc.inp i = _
    unfold loc
    rw [par_inp]
    refine Fin.addCases (m := 14) (n := 1) (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, bus.2.inp i, (gated i).inp, inPort,
        dif_pos (show ((Fin.castAdd 1 i : Fin 15) : ℕ) < 14 from i.isLt)]
      rfl
    · rw [Fin.append_right]
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change tok.g.inp 0 = _
      rw [tok.inp]
      simp [inPort]
  · change loc.fn x (perm c) = _
    rw [loc_fn]; rfl

/-- **The zone feed**: some feed with the spec. -/
def feed : LGate 15 40 := Classical.choose feed_exists

lemma feed_spec : FeedSpec feed := Classical.choose_spec feed_exists

/-- **A zone**: a feed, the core, the probe out. -/
noncomputable def zone : SGate 15 1 :=
  ZoneStage.zone G₀ feed feed_spec.period (by rw [feed_spec.latency]; decide)
    feed_spec.out ZT ZP feed_spec.tight feed_spec.procs outFacts.2.1 outFacts.2.2


end ZoneModule
