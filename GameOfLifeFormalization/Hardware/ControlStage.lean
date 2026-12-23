import GameOfLifeFormalization.Hardware.Blocks
import GameOfLifeFormalization.Hardware.PathStage

noncomputable section

/-!
# The first stage: the controller and the token trees

`ControlStage = ofLGateOn ((F' ‖ tree₀ ‖ tree₁ ‖ tree₂).fixIn ι) P κ`, `F' = Blocks.delayed B 2` the
controller block (width `245 + w`) at lag 2, inputs at column 0, outputs at `xo = 60 + B.X`. `ι`
feeds the answers, tails and looped lanes; `κ` keeps the gated lanes (`5 + 110 z + gm m`), tokens,
returns and looped lanes, the others being `false` while the constant lane is on (`Geo.hoff`, from
`Controller`).
-/

set_option linter.unusedVariables false

namespace ControlStage

open LifeSet Device LGate SGate ZoneModule ZoneStage Regions OddTree.Geo Loop ZoneBank ZonePath PathStage

/-- The controller's kept lanes: the gated groups and the looped lanes. -/
def Kept (l : ℕ) : Prop := (5 ≤ l ∧ l < 239 ∧ (l - 5) % 110 < 14) ∨ 245 ≤ l

instance (l : ℕ) : Decidable (Kept l) := by unfold Kept; infer_instance

/-- The global parameters with the controller block. -/
structure Geo extends toS2 : PathStage.Geo where
  B : StdBlock kitG (245 + w)
  hX : xo = 60 + B.X
  hkB : k = B.k
  cst : ℕ
  hcst : cst < w
  hoff : ∀ y : Fin (245 + w) → Bool, y ⟨245 + cst, by omega⟩ = true →
    ∀ l : Fin (245 + w), ¬ Kept l → B.g.fn y l = false

variable (G : ControlStage.Geo)

/-- The zone path's parameters. -/
abbrev tg : TokenReturn.Geo := G.toS2.toGeo

/-- The controller block at lag 2. -/
def Fp : LGate (245 + G.w) (245 + G.w) := Blocks.delayed G.B 2 (by norm_num)

/-- Where the controller's bodies lie. -/
def FT : BoundingBox := ⟨-kitG.A₁, kitG.P * (244 + (G.w : ℤ)) + kitG.A₂, 70, G.xo - 3⟩
/-- Where the controller works. -/
def FP : BoundingBox := ⟨-kitG.A₁, kitG.P * (244 + (G.w : ℤ)) + kitG.A₂, -3, G.xo + 13⟩

lemma Fp_inp (l : Fin (245 + G.w)) : (Fp G).inp l = ⟨.east, (kitG.P * (l : ℤ), 0), 2⟩ := by
  rw [Fp, Blocks.delayed_inp]
  simp [BusGeom.lane, kitG, Port.later, mul_comm]

lemma Fp_out (l : Fin (245 + G.w)) : (Fp G).out l = ⟨.east, (kitG.P * (l : ℤ), G.xo), 2⟩ := by
  rw [Fp, Blocks.delayed_out, G.hX]
  simp [BusGeom.lane, kitG, Port.later, mul_comm]

lemma Fp_latency : (Fp G).latency = 2 * G.xo + 1200 * G.k := by
  rw [Fp, Blocks.delayed_latency, G.hX, G.hkB]
  simp only [kitG, bumpA]
  ring

lemma Fp_tight : Covered (Fp G).tight [FT G] := by
  intro b hb
  have h1 := Blocks.pre_tight G.B b hb
  have h2 := (Blocks.pre G.B).htight b hb
  rw [Blocks.pre_X] at h2
  refine ⟨FT G, List.mem_singleton_self _, ?_⟩
  simp only [BusGeom.TightOK, BusGeom.Band, BusGeom.RowsOK, kitG] at h2
  simp only [FT, BoundingBox.Sub, G.hX, kitG_P, kitG_A₁, kitG_A₂]
  push_cast at h2 ⊢
  omega

lemma Fp_procs : Covered (Fp G).procs [FP G] := by
  intro b hb
  refine ⟨FP G, List.mem_singleton_self _, ?_⟩
  change b ∈ (Blocks.pre G.B).g.procs ++ ((Blocks.pre G.B).g.tight ++
    (Blocks.delaySpec G.B 2 (by norm_num)).outs) at hb
  simp only [FP, BoundingBox.Sub, G.hX, kitG_P, kitG_A₁, kitG_A₂]
  rcases List.mem_append.mp hb with hb | hb
  · have h := (Blocks.pre G.B).hprocs b hb
    rw [Blocks.pre_X] at h
    simp only [BusGeom.ProcOK, BusGeom.Band, BusGeom.RowsOK, kitG] at h
    push_cast at h ⊢
    omega
  rcases List.mem_append.mp hb with hb | hb
  · have h := (Blocks.pre G.B).htight b hb
    rw [Blocks.pre_X] at h
    simp only [BusGeom.TightOK, BusGeom.Band, BusGeom.RowsOK, kitG] at h
    push_cast at h ⊢
    omega
  · simp only [DelaySpec.outs, List.mem_ofFn] at hb
    obtain ⟨j, rfl⟩ := hb
    rw [(Blocks.pre G.B).hout, Blocks.pre_X, BusGeom.lane_corridor]
    have := j.isLt
    simp only [Blocks.delaySpec, kitG]
    push_cast
    omega

/-- Tree `z`. -/
abbrev tr (z : Fin 3) : LGate 1 2 := OddTree.tree (tg G) z

/-- The trees' bodies. -/
def treesT : List BoundingBox :=
  OddTree.treeT (tg G) 0 ++ OddTree.treeT (tg G) 1 ++ OddTree.treeT (tg G) 2
/-- The trees' work. -/
def treesC : List BoundingBox :=
  OddTree.coarse (tg G) 0 ++ OddTree.coarse (tg G) 1 ++ OddTree.coarse (tg G) 2

lemma treeT_eq (z : Fin 3) : OddTree.treeT (tg G) z =
    (OddTree.fk (tg G) z).tight ++ (sTiles (tg G) z ++ bTiles (tg G) z) := rfl

attribute [layout] treeT_eq OddTree.fk OddTree.coarse OddTree.sideS OddTree.sideB FT FP tg

lemma bs_app_r {A B C : List BoundingBox} (h : BoxesSep A B) (h' : BoxesSep A C) :
    BoxesSep A (B ++ C) := by
  intro a ha b hb
  rcases List.mem_append.mp hb with hb | hb
  exacts [h a ha b hb, h' a ha b hb]

lemma treeT_sep (a b : Fin 3) (h : a < b) :
    BoxesSep (OddTree.treeT (tg G) a) (OddTree.treeT (tg G) b) := by layout_close

lemma treeC_sep (a b : Fin 3) (h : a < b) :
    BoxesSep (OddTree.coarse (tg G) a) (OddTree.coarse (tg G) b) := by layout_close

lemma FT_tree (z : Fin 3) : BoxesSep [FT G] (OddTree.treeT (tg G) z) := by layout_close

lemma FP_tree (z : Fin 3) : BoxesSep [FP G] (OddTree.coarse (tg G) z) := by layout_close

def spec12 : ParSpec (tr G 1) (tr G 2) where
  hlat := by rw [OddTree.tree_latency, OddTree.tree_latency]
  sep_bodies := BoxesSep.of_covered (OddTree.tree_tight _ 1) (OddTree.tree_tight _ 2) (treeT_sep G 1 2 (by decide))
  sep_proc := BoxesSep.of_covered (OddTree.tree_procs _ 1) (OddTree.tree_procs _ 2) (treeC_sep G 1 2 (by decide))

/-- Trees 1 and 2. -/
def T12 : LGate 2 4 := (tr G 1).par (tr G 2) (spec12 G)

def spec012 : ParSpec (tr G 0) (T12 G) where
  hlat := by show (tr G 0).latency = (tr G 1).latency; rw [OddTree.tree_latency, OddTree.tree_latency]
  sep_bodies := BoxesSep.of_covered (OddTree.tree_tight _ 0)
    (Covered.append (OddTree.tree_tight _ 1).left (OddTree.tree_tight _ 2).right)
    (bs_app_r (treeT_sep G 0 1 (by decide)) (treeT_sep G 0 2 (by decide)))
  sep_proc := BoxesSep.of_covered (OddTree.tree_procs _ 0)
    (Covered.append (OddTree.tree_procs _ 1).left (OddTree.tree_procs _ 2).right)
    (bs_app_r (treeC_sep G 0 1 (by decide)) (treeC_sep G 0 2 (by decide)))

/-- The three trees. -/
def T012 : LGate 3 6 := (tr G 0).par (T12 G) (spec012 G)

lemma T012_tight : Covered (T012 G).tight (treesT G) := by
  rw [treesT, List.append_assoc]; exact par_tight_covered _ (OddTree.tree_tight _ 0)
    (par_tight_covered _ (OddTree.tree_tight _ 1) (OddTree.tree_tight _ 2))

lemma T012_procs : Covered (T012 G).procs (treesC G) := by
  rw [treesC, List.append_assoc]; exact par_procs_covered _ (OddTree.tree_procs _ 0)
    (par_procs_covered _ (OddTree.tree_procs _ 1) (OddTree.tree_procs _ 2))

def specF : ParSpec (Fp G) (T012 G) where
  hlat := by show _ = (tr G 0).latency; rw [Fp_latency, OddTree.tree_latency]
  sep_bodies := BoxesSep.of_covered (Fp_tight G) (T012_tight G)
    (bs_app_r (bs_app_r (FT_tree G 0) (FT_tree G 1)) (FT_tree G 2))
  sep_proc := BoxesSep.of_covered (Fp_procs G) (T012_procs G)
    (bs_app_r (bs_app_r (FP_tree G 0) (FP_tree G 1)) (FP_tree G 2))

/-- **The controller beside the three trees.** -/
def Fpar : LGate ((245 + G.w) + 3) ((245 + G.w) + 6) := (Fp G).par (T012 G) (specF G)

lemma Fpar_period : (Fpar G).period ∣ Kit.period :=
  Nat.lcm_dvd (Blocks.pre G.B).hper (Nat.lcm_dvd (OddTree.tree_period _ 0)
    (Nat.lcm_dvd (OddTree.tree_period _ 1) (OddTree.tree_period _ 2)))

lemma Fpar_inp_F (l : Fin (245 + G.w)) : (Fpar G).inp (Fin.castAdd 3 l) = (Fp G).inp l :=
  Fin.append_left _ _ l

lemma Fpar_inp_T (z : Fin 3) : (Fpar G).inp (Fin.natAdd (245 + G.w) z) = (tr G z).inp 0 := by
  show Fin.append (Fp G).inp (T012 G).inp (Fin.natAdd (245 + G.w) z) = _
  rw [Fin.append_right]
  fin_cases z <;> rfl

lemma Fpar_out_F (l : Fin (245 + G.w)) : (Fpar G).out (Fin.castAdd 6 l) = (Fp G).out l :=
  Fin.append_left _ _ l

lemma Fpar_out_T (z : Fin 3) (o : Fin 2) :
    (Fpar G).out (Fin.natAdd (245 + G.w) ⟨2 * z + o, by omega⟩) = (tr G z).out o := by
  show Fin.append (Fp G).out (T012 G).out (Fin.natAdd (245 + G.w) _) = _
  rw [Fin.append_right]
  fin_cases z <;> fin_cases o <;> rfl

lemma Fpar_fn_lt (y : Fin ((245 + G.w) + 3) → Bool) (j : ℕ) (h : j < 245 + G.w) :
    (Fpar G).fn y ⟨j, by omega⟩ = G.B.g.fn (fun i => y (Fin.castAdd 3 i)) ⟨j, h⟩ := by
  show Fin.append _ _ _ = _
  rw [Fin.append_val, dif_pos h, show (Fp G).fn = G.B.g.fn from Blocks.delayed_fn _ _ _]

/-- The inputs fed: answers, tails, looped lanes (the second stage's outputs, in order). -/
def ι (k : Fin (6 + G.w)) : Fin ((245 + G.w) + 3) :=
  if h : (k : ℕ) < 3 then ⟨2 - k, by omega⟩
  else if h' : (k : ℕ) < 6 then ⟨245 + G.w + (k - 3), by omega⟩
  else ⟨245 + (k - 6), by omega⟩

/-- The outputs kept: the second stage's inputs, in order. -/
def κ (i : Fin (48 + G.w)) : Fin ((245 + G.w) + 6) :=
  if h : (i : ℕ) < 45 then
    (if (i : ℕ) % 15 < 14 then ⟨5 + 110 * ((i : ℕ) / 15) + Fan.gm ((i : ℕ) % 15), by unfold Fan.gm; omega⟩
     else ⟨245 + G.w + 2 * ((i : ℕ) / 15) + 1, by omega⟩)
  else if h' : (i : ℕ) < 48 then ⟨245 + G.w + 2 * ((i : ℕ) - 45), by omega⟩
  else ⟨245 + ((i : ℕ) - 48), by omega⟩

lemma ι_inj : Function.Injective (ι G) := by
  intro a b h
  have h' := congrArg Fin.val h
  have := a.isLt; have := b.isLt
  ext
  simp only [ι] at h'
  split_ifs at h' <;> simp at h' <;> omega

lemma ι_lo (i : Fin (6 + G.w)) (h : (i : ℕ) < 3) : ι G i = Fin.castAdd 3 ⟨2 - i, by omega⟩ := by
  ext; simp only [ι, Fin.val_castAdd]; rw [dif_pos h]

lemma ι_mid (i : Fin (6 + G.w)) (h : 3 ≤ (i : ℕ)) (h' : (i : ℕ) < 6) :
    ι G i = Fin.natAdd (245 + G.w) ⟨i - 3, by omega⟩ := by
  ext; simp only [ι, Fin.val_natAdd]; rw [dif_neg (by omega), dif_pos h']

lemma ι_hi (i : Fin (6 + G.w)) (h : 6 ≤ (i : ℕ)) :
    ι G i = Fin.castAdd 3 ⟨245 + (i - 6), by have := i.isLt; omega⟩ := by
  ext; simp only [ι, Fin.val_castAdd]; rw [dif_neg (by omega), dif_neg (by omega)]

lemma κ_gated (i : Fin (48 + G.w)) (h : (i : ℕ) < 45) (h' : (i : ℕ) % 15 < 14) : κ G i =
    Fin.castAdd 6 ⟨5 + 110 * ((i : ℕ) / 15) + Fan.gm ((i : ℕ) % 15), by unfold Fan.gm; omega⟩ := by
  ext; simp [κ, h, h']

lemma κ_tok (i : Fin (48 + G.w)) (h : (i : ℕ) < 45) (h' : ¬ (i : ℕ) % 15 < 14) : κ G i =
    Fin.natAdd (245 + G.w) ⟨2 * ((⟨(i : ℕ) / 15, by omega⟩ : Fin 3) : ℕ) + ((1 : Fin 2) : ℕ),
      by simp; omega⟩ := by
  ext; simp [κ, h, h']; omega

lemma κ_ret (i : Fin (48 + G.w)) (h : 45 ≤ (i : ℕ)) (h' : (i : ℕ) < 48) : κ G i =
    Fin.natAdd (245 + G.w) ⟨2 * ((⟨(i : ℕ) - 45, by omega⟩ : Fin 3) : ℕ) + ((0 : Fin 2) : ℕ),
      by simp; omega⟩ := by
  ext; simp [κ, h', show ¬ (i : ℕ) < 45 by omega]

lemma κ_loop (i : Fin (48 + G.w)) (h : 48 ≤ (i : ℕ)) :
    κ G i = Fin.castAdd 6 ⟨245 + ((i : ℕ) - 48), by have := i.isLt; omega⟩ := by
  ext; simp [κ, show ¬ (i : ℕ) < 45 by omega, show ¬ (i : ℕ) < 48 by omega]

lemma ι_cst : ι G ⟨6 + G.cst, by have := G.hcst; omega⟩ = Fin.castAdd 3 ⟨245 + G.cst, by have := G.hcst; omega⟩ := by
  ext
  simp only [ι]
  rw [dif_neg (by simp; omega), dif_neg (by simp)]
  simp

/-- The constant lane is on. -/
def P (x : Fin (6 + G.w) → Bool) : Prop := x ⟨6 + G.cst, by have := G.hcst; omega⟩ = true

lemma hκ : ∀ x, P G x → ∀ j, ((Fpar G).fixIn (ι G)).fn x j = true → ∃ i, κ G i = j := by
  intro x hx j hj
  have hj' := j.isLt
  by_cases hT : (j : ℕ) < 245 + G.w
  · by_cases hK : Kept j
    · rcases hK with ⟨h1, h2, h3⟩ | h1
      · -- a gated lane
        refine ⟨⟨15 * (((j : ℕ) - 5) / 110) + Fan.gm (((j : ℕ) - 5) % 110), by unfold Fan.gm; omega⟩, ?_⟩
        ext; simp only [κ]; unfold Fan.gm; split_ifs <;> simp <;> omega
      · -- a looped lane
        refine ⟨⟨48 + ((j : ℕ) - 245), by omega⟩, ?_⟩
        ext; simp only [κ]; split_ifs <;> simp <;> omega
    · exfalso
      rw [fixIn_fn, show j = ⟨(j : ℕ), by omega⟩ from rfl, Fpar_fn_lt G _ j hT] at hj
      have hc : (fun i => extIn (ι G) x (Fin.castAdd 3 i)) ⟨245 + G.cst, by have := G.hcst; omega⟩
          = true := by
        show extIn (ι G) x (Fin.castAdd 3 ⟨245 + G.cst, _⟩) = true
        rw [← ι_cst, extIn_apply _ (ι_inj G)]
        exact hx
      rw [G.hoff _ hc ⟨j, hT⟩ hK] at hj
      exact Bool.false_ne_true hj
  · -- a tree's output
    by_cases ho : ((j : ℕ) - (245 + G.w)) % 2 = 1
    · refine ⟨⟨15 * (((j : ℕ) - (245 + G.w)) / 2) + 14, by omega⟩, ?_⟩
      ext; simp only [κ]; split_ifs <;> simp <;> omega
    · refine ⟨⟨45 + ((j : ℕ) - (245 + G.w)) / 2, by omega⟩, ?_⟩
      ext; simp only [κ]; split_ifs <;> simp <;> omega

lemma S1_hL : Kit.period ∣ ((Fpar G).fixIn (ι G)).latency := by
  rw [fixIn_latency, show (Fpar G).latency = _ from Fp_latency G, G.hX]
  obtain ⟨q, hq⟩ := G.B.hX
  exact ⟨2 + q + 20 * G.k, by (simp only [consts] at *; omega)⟩

/-- **The first stage.** -/
noncomputable def stage : SGate (6 + G.w) (48 + G.w) :=
  SGate.ofLGateOn ((Fpar G).fixIn (ι G)) (Fpar_period G) (S1_hL G) (P G) (κ G) (hκ G)

lemma stage_inp (k : Fin (6 + G.w)) : (stage G).inp k = (Fpar G).inp (ι G k) := rfl
lemma stage_out (i : Fin (48 + G.w)) : (stage G).out i = (Fpar G).out (κ G i) := rfl

end ControlStage
