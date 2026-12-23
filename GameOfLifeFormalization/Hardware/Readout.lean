import GameOfLifeFormalization.Hardware.LoopSem

/-!
# Reading the loop

The remaining fields of `LifeLoop`: fresh registers, settling, and the read-out windows. Settling is
a statement about one register's train: idling only raises its clock `τ`, and past `endTime` the
train is its final constellation (`Register.cfgAt_done`).
-/

open LifeSet Device LGate SGate ZoneData ZoneModule ZoneStage Regions ZonePath PathStage ControlStage
open ZoneCore TickMachine CounterMachine Controller LoopInst Register RegisterTable

namespace Readout

/-- A register holding the block at `v`, nothing in flight. -/
def fresh (v : ℕ) : St := ⟨blk, v, [], 0⟩

theorem fresh_valid (v : ℕ) : Valid G₀ (fresh v) where
  sp := ⟨by simp [fresh], by simp [fresh]⟩
  head := by simp [fresh]
  dvd := dvd_zero 4
  emit := by simp [fresh]
  ge := by show (0 : ℤ) ≤ (v : ℤ); omega
  old := by simp [fresh]
  good := Or.inl ⟨v, rfl⟩

lemma fresh_reg (v : ℕ) : (fresh v).reg = ⟨v, false⟩ := by
  show (⟨((v : ℤ)).toNat, decide (blk = loaf)⟩ : AReg) = _
  simp only [Int.toNat_natCast, AReg.mk.injEq, true_and]
  decide

/-- Nothing left in flight: the train has reacted completely. -/
def Settled (st : St) : Prop := table.endTime st.s st.n st.gs ≤ st.τ

variable {S V : Type} [Fintype S] [DecidableEq S] [Inhabited S] [Fintype V] [DecidableEq V]
  [Inhabited V] (δ : S → Act Reg S) (disp : S → V)

/-- The length of an idle tick for a register. -/
noncomputable def C : ℕ :=
  (ControlStage.stage (geo δ disp)).T + (fanS (tg (geo δ disp))).T + Frame.feedLatency + G₀.T + (retS (tg (geo δ disp))).T

lemma h4 {t : ℕ} (h : Kit.period ∣ t) : 4 ∣ t := (by norm_num : (4 : ℕ) ∣ Kit.period).trans h

/-- Three idle stretches around an idle `next`, for any latencies: the clock only advances. -/
lemma idle_chain {st : St} (hv : Valid G₀ st) {a b e c : ℕ} (ha : 4 ∣ a) (hb : 4 ∣ b) (he : 4 ∣ e) :
    idleSt G₀ (ZoneCore.next G₀ (waitSt (idleSt G₀ (idleSt G₀ st a) b) e) .idle) c =
      waitSt st (a + b + e + G₀.T + c) := by
  obtain ⟨e₁, v₁⟩ := idleSt_valid hv ha
  obtain ⟨e₂, v₂⟩ := idleSt_valid v₁ hb
  have v₄ := valid_wait G₀ (valid_wait G₀ v₂ he) (T_dvd G₀)
  rw [e₂, e₁] at v₄ ⊢
  show idleSt G₀ (waitSt _ G₀.T) _ = _
  rw [idleSt, if_pos v₄]
  simp only [waitSt, St.mk.injEq, true_and]
  ring

/-- **An idle tick** only advances the register's clock. -/
lemma nxt_idle {st : St} (hv : Valid G₀ st) :
    LoopSem.nxt δ disp st .idle = waitSt st (C δ disp) ∧ Valid G₀ (LoopSem.nxt δ disp st .idle) :=
  ⟨idle_chain hv (h4 (ControlStage.stage _).hT) (h4 (fanS _).hT) (by simp only [consts]; norm_num),
    (LoopSem.nxt_spec δ disp st .idle hv trivial).1⟩

/-- A step that only waits `c`, iterated `j` times, waits `j * c`. -/
lemma iterate_wait {f : St → St} {c : ℕ} (hf : ∀ st, Valid G₀ st → f st = waitSt st c ∧ Valid G₀ (f st))
    {st : St} (hv : Valid G₀ st) (j : ℕ) : f^[j] st = waitSt st (j * c) ∧ Valid G₀ (f^[j] st) := by
  induction j with
  | zero => exact ⟨by simp [waitSt], hv⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨e, v⟩ := hf _ ih.2
    refine ⟨?_, v⟩
    rw [e, ih.1]
    simp only [waitSt, St.mk.injEq, true_and]
    ring

lemma iter_idle {st : St} (hv : Valid G₀ st) (j : ℕ) :
    (fun st => LoopSem.nxt δ disp st .idle)^[j] st = waitSt st (j * C δ disp) ∧
      Valid G₀ ((fun st => LoopSem.nxt δ disp st .idle)^[j] st) :=
  iterate_wait (fun _ h => nxt_idle δ disp h) hv j

/-- Waiting `j ≥ endTime` steps of length `c ≥ 1` settles a train. -/
lemma settled_wait (st : St) {c j : ℕ} (hc : 1 ≤ c) (hj : table.endTime st.s st.n st.gs ≤ j) :
    Settled (waitSt st (j * c)) := by
  show table.endTime st.s st.n st.gs ≤ st.τ + j * c
  nlinarith

/-- **An idle register settles.** -/
theorem settle (st : St) (hv : Valid G₀ st) :
    ∃ N, ∀ j ≥ N, Settled ((fun st => LoopSem.nxt δ disp st .idle)^[j] st) :=
  ⟨_, fun j hj => (iter_idle δ disp hv j).1 ▸ settled_wait st (by unfold C; (simp only [consts] at *; omega)) hj⟩

section Window

/-- The reference ship: east, lag 2, at the origin. -/
def P0 : Port := ⟨.east, (0, 0), 2⟩


attribute [local irreducible] Port.ship

/-- The window cell of controller lane `l`. -/
def wc (l : ℕ) : ℤ × ℤ := (kitG.P * (l : ℤ) + 1, 2)

lemma far_irrefl (p : ℤ × ℤ) : ¬ Far p p := by unfold Far; omega

lemma ship_rows (l : ℤ) (q : Port) (hq : q = ⟨.east, (kitG.P * l, 0), 2⟩) (p : ℤ × ℤ)
    (hp : p ∈ q.ship) : kitG.P * l - 1 ≤ p.1 ∧ p.1 ≤ kitG.P * l + 4 ∧ 0 ≤ p.2 ∧ p.2 ≤ 9 := by
  have := ship_in_shipBox q.dir q.phase 1 q.lag (by subst hq; show 2 ≤ 4; norm_num) p (by rwa [Port.ship] at hp)
  subst hq
  simp only [ShipBox] at this
  omega

lemma lgate_ship_procs {n m : ℕ} (g : LGate n m) (i : Fin n) (q : Port) (hq : g.inp i = q)
    {p : ℤ × ℤ} (hp : p ∈ q.ship) : p ∈ boxSet g.procs :=
  g.proc (fun _ => true) 0 (Nat.zero_le _) p
    (Finset.mem_union_left _ (mem_signals.2 ⟨i, rfl, hq ▸ hp⟩))

lemma wc_mem (l : ℕ) (q : Port) (hq : q = ⟨.east, (kitG.P * (l : ℤ), 0), 2⟩) : wc l ∈ q.ship := by
  rw [hq, show (⟨.east, (kitG.P * (l : ℤ), 0), 2⟩ : Port) = P0.translate (kitG.P * (l : ℤ), 0) by
    simp [P0, Port.translate], Port.ship_translate]
  exact Finset.mem_image.2 ⟨((1 : ℤ), (2 : ℤ)), by decide +kernel, by simp [wc]; ring⟩

variable (G : ControlStage.Geo)

attribute [local irreducible] ControlStage.T012 ControlStage.Fp

lemma Fp_inp' (l : Fin (245 + G.w)) :
    (ControlStage.Fp G).inp l = ⟨.east, (kitG.P * ((l : ℕ) : ℤ), 0), 2⟩ := by
  rw [ControlStage.Fp_inp]

lemma wc_FP (l : Fin (245 + G.w)) : InBox (ControlStage.FP G) (wc l) := by
  have hl := l.isLt
  have hl' : ((l : ℕ) : ℤ) < 245 + (G.w : ℤ) := by exact_mod_cast hl
  simp only [InBox, ControlStage.FP, wc, kitG_P_int, kitG_A₁_int, kitG_A₂_int]
  refine ⟨by omega, by omega, by omega, ?_⟩
  have := G.hxo'
  omega


/-- A window cell is not in the trees' work boxes. -/
lemma wc_not_trees (l : Fin (245 + G.w)) {q : ℤ × ℤ} (hq : q ∈ boxSet (ControlStage.T012 G).procs) : q ≠ wc l := by
  obtain ⟨b, hb, hqb⟩ := hq
  obtain ⟨e, he, hbe⟩ := ControlStage.T012_procs G b hb
  have := far_of_boxes (ControlStage.bs_app_r (ControlStage.bs_app_r (ControlStage.FP_tree G 0) (ControlStage.FP_tree G 1)) (ControlStage.FP_tree G 2) _
    (List.mem_singleton_self _) e he) (wc_FP G l) (InBox.mono hqb hbe)
  rintro rfl; exact far_irrefl _ this

/-- A window cell is in the first stage's work region. -/
lemma g_body (s : (GlobalLoop.g G).S) :
    (GlobalLoop.g G).body s = (ControlStage.stage G).body s.1 ∪ (PathStage.stage G.toS2).body s.2 := rfl

lemma wc_procs (l : Fin (245 + G.w)) : wc l ∈ (ControlStage.stage G).procs := by
  have h0 : wc l ∈ boxSet (ControlStage.Fp G).procs := lgate_ship_procs (ControlStage.Fp G) l _ (Fp_inp' G l) (wc_mem l _ rfl)
  show wc l ∈ boxSet ((ControlStage.Fp G).procs ++ (ControlStage.T012 G).procs)
  rw [Regions.boxSet_append]
  exact Or.inl h0

/-- A window cell is not in any body of the loop. -/
lemma wc_body (l : Fin (245 + G.w)) (s : (GlobalLoop.g G).S) : wc l ∉ (GlobalLoop.g G).body s := by
  rw [g_body]
  rintro (h | h)
  · change wc l ∈ (ControlStage.Fp G).body ∪ (ControlStage.T012 G).body at h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨b, hb, hin⟩ := (ControlStage.Fp G).body_tight 0 _ h
      obtain ⟨e, he, hbe⟩ := ControlStage.Fp_tight G b hb
      have := InBox.mono hin hbe
      simp only [List.mem_singleton] at he; subst he
      simp only [InBox, ControlStage.FT, wc] at this; omega
    · exact wc_not_trees G l ((ControlStage.T012 G).proc (fun _ => true) 0 (Nat.zero_le _) _ (Finset.mem_union_right _ h)) rfl
  · have ht := (PathStage.stage G.toS2).idle_in s.2 0
    rw [Function.iterate_zero_apply] at ht
    exact far_irrefl _ (GlobalLoop.procs_far_tight G _ (wc_procs G l) _ (ht h))

lemma g_inp (i : Fin (6 + G.w)) : (GlobalLoop.g G).inp i = (ControlStage.Fpar G).inp (ControlStage.ι G i) := rfl

lemma Fpar_inp_T' (z : Fin 3) : (ControlStage.Fpar G).inp (Fin.natAdd (245 + G.w) z) = (ControlStage.T012 G).inp z :=
  Fin.append_right _ _ z

/-- The lane of loop input `k ≥ 6`. -/
def ll (k : Fin (6 + G.w)) (hk : 6 ≤ (k : ℕ)) : Fin (245 + G.w) :=
  ⟨245 + (k - 6), by have := k.isLt; omega⟩

/-- **A window.** The window cell of a looped lane is in the picture exactly when the lane
    carries a ship. -/
theorem window (x : Fin (6 + G.w) → Bool) (s : (GlobalLoop.g G).S) (k : Fin (6 + G.w))
    (hk : 6 ≤ (k : ℕ)) :
    wc (ll G k hk) ∈ sig (GlobalLoop.g G).inp x ∪ (GlobalLoop.g G).body s ↔ x k = true := by
  constructor
  · rintro (h | h)
    · obtain ⟨i, hi, hp⟩ := mem_signals.1 (Finset.mem_coe.1 h)
      rw [g_inp] at hp
      have hkl := k.isLt
      by_cases h3 : (i : ℕ) < 3
      · rw [ι_lo G i h3, ControlStage.Fpar_inp_F] at hp
        have := ship_rows _ _ (Fp_inp' G _) _ hp
        simp only [wc, ll, kitG_P_int] at this; push_cast at this; omega
      by_cases h6 : (i : ℕ) < 6
      · rw [ι_mid G i (by omega) h6, Fpar_inp_T'] at hp
        exact absurd rfl (wc_not_trees G _ (lgate_ship_procs (ControlStage.T012 G) _ _ rfl hp))
      · rw [ι_hi G i (by omega), ControlStage.Fpar_inp_F] at hp
        have := ship_rows _ _ (Fp_inp' G _) _ hp
        simp only [wc, ll, kitG_P_int] at this; push_cast at this
        have e : i = k := by ext; omega
        rw [← e]; exact hi
    · exact absurd h (wc_body G _ s)
  · intro hx
    refine Or.inl (Finset.mem_coe.2 (mem_signals.2 ⟨k, hx, ?_⟩))
    rw [g_inp, ι_hi G k hk, ControlStage.Fpar_inp_F]
    exact wc_mem _ _ (Fp_inp' G _)

end Window

noncomputable section Show

/-- The picture of the loop between ticks. -/
def pic (c : Ctl Reg S) (a : Reg → Bool) (zs : Reg → St) (j : LoopSem.Jk δ disp) : Set (ℤ × ℤ) :=
  sig (loop δ disp).inp (LoopSem.sx δ disp c a j) ∪ (loop δ disp).body (LoopSem.sst δ disp zs)

/-- Loop input `6 + i` (a looped lane). -/
def lk (i : ℕ) (hi : i < nL S V) : Fin (6 + (geo δ disp).w) :=
  ⟨6 + i, by have := LoopSem.geo_w δ disp; omega⟩

/-- The window cell of looped lane `i`. -/
def cellL (i : ℕ) (hi : i < nL S V) : ℤ × ℤ := wc (ll (geo δ disp) (lk δ disp i hi) (by simp [lk]))

lemma cellL_mem (c : Ctl Reg S) (a : Reg → Bool) (zs : Reg → St) (j : LoopSem.Jk δ disp) (i : ℕ)
    (hi : i < nL S V) : cellL δ disp i hi ∈ pic δ disp c a zs j ↔ loopBit δ disp c i = true := by
  unfold pic cellL
  refine (window (geo δ disp) (LoopSem.sx δ disp c a j) (LoopSem.sst δ disp zs) _ _).trans ?_
  erw [LoopSem.sx_hi δ disp c a j (6 + i) (by have := w_eq δ disp; omega) (by omega)]
  rw [dif_pos (by omega), show 6 + i - 6 = i by omega]


/-- The halt cell. -/
def hcell : ℤ × ℤ := cellL δ disp (nC S) (by unfold nL; omega)

/-- **The halting window.** -/
theorem halt (c : Ctl Reg S) (a : Reg → Bool) (zs : Reg → St) (j : LoopSem.Jk δ disp) :
    ((∀ p ∈ ({hcell δ disp} : Finset (ℤ × ℤ)), p ∈ pic δ disp c a zs j ↔ p ∈ ({hcell δ disp} : Finset (ℤ × ℤ))) ↔
      ∃ s, c = .run s ∧ δ s = .halt) := by
  simp only [Finset.mem_singleton, forall_eq, iff_true]
  rw [hcell, cellL_mem, loopBit, if_neg (lt_irrefl _), if_pos rfl, haltedB_iff]

lemma disp_lt (i : Fin (nV V)) : nC S + 1 + i < nL S V := by have := i.isLt; unfold nL; omega

/-- The display cell of `v`. -/
noncomputable def dcell (v : V) : ℤ × ℤ :=
  cellL δ disp (nC S + 1 + Fintype.equivFin V v) (disp_lt _)

/-- The display window. -/
noncomputable def viewW : Finset (ℤ × ℤ) := Finset.univ.image (dcell δ disp)

open Classical in
/-- Reading the display. -/
noncomputable def view (w : Finset (ℤ × ℤ)) : V :=
  if h : ∃ v, dcell δ disp v ∈ w then Classical.choose h else default

lemma dcell_mem (s : S) (a : Reg → Bool) (zs : Reg → St) (j : LoopSem.Jk δ disp) (v : V) :
    dcell δ disp v ∈ pic δ disp (.run s) a zs j ↔ v = disp s := by
  rw [dcell, cellL_mem, loopBit, if_neg (by omega), if_neg (by omega)]
  simp only [dispC, codeOf, decide_eq_true_eq, show nC S + 1 + ((Fintype.equivFin V v : ℕ)) - nC S - 1 =
    Fintype.equivFin V v by omega]
  constructor
  · intro h; exact ((Fintype.equivFin V).injective (Fin.ext h)).symm
  · rintro rfl; rfl

/-- **The display window.** -/
theorem shows (s : S) (a : Reg → Bool) (zs : Reg → St) (j : LoopSem.Jk δ disp) (w : Finset (ℤ × ℤ))
    (hw : ∀ p, p ∈ w ↔ p ∈ viewW δ disp ∧ p ∈ pic δ disp (.run s) a zs j) :
    view δ disp w = disp s := by
  have hin : ∃ v, dcell δ disp v ∈ w :=
    ⟨disp s, (hw _).2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (dcell_mem δ disp s a zs j _).2 rfl⟩⟩
  rw [view, dif_pos hin]
  exact (dcell_mem δ disp s a zs j _).1 ((hw _).1 (Classical.choose_spec hin)).2

end Show

section Comp

variable {n m k n₂ m₂ : ℕ}

lemma body_in_tight (A : SGate n m) (s : A.S) {p : ℤ × ℤ} (h : p ∈ A.body s) : p ∈ A.tight :=
  A.idle_in s 0 h

/-- A cell inside the second stage's tight region is only ever that stage's. -/
lemma seq_mem_B {A : SGate n m} {B : SGate m k} {hio h₁ h₂ h₃} (s : A.S × B.S) {p : ℤ × ℤ}
    (hp : p ∈ B.tight) : p ∈ (SGate.seq A B hio h₁ h₂ h₃).body s ↔ p ∈ B.body s.2 :=
  ⟨fun h => h.elim (fun h => absurd (h₃ _ (body_in_tight A _ h) _ hp) (far_irrefl _)) id, Or.inr⟩

lemma seq_mem_A {A : SGate n m} {B : SGate m k} {hio h₁ h₂ h₃} (s : A.S × B.S) {p : ℤ × ℤ}
    (hp : p ∈ A.tight) : p ∈ (SGate.seq A B hio h₁ h₂ h₃).body s ↔ p ∈ A.body s.1 :=
  ⟨fun h => h.elim id (fun h => absurd (h₃ _ hp _ (body_in_tight B _ h)) (far_irrefl _)), Or.inl⟩

lemma par_mem_A {A : SGate n m} {B : SGate n₂ m₂} {hT h hA hB} (s : A.S × B.S) {p : ℤ × ℤ}
    (hp : p ∈ A.tight) : p ∈ (SGate.par A B hT h hA hB).body s ↔ p ∈ A.body s.1 :=
  ⟨fun h' => h'.elim id (fun h' => absurd (h _ (hA hp) _ (hB (body_in_tight B _ h'))) (far_irrefl _)),
    Or.inl⟩

lemma par_mem_B {A : SGate n m} {B : SGate n₂ m₂} {hT h hA hB} (s : A.S × B.S) {p : ℤ × ℤ}
    (hp : p ∈ B.tight) : p ∈ (SGate.par A B hT h hA hB).body s ↔ p ∈ B.body s.2 :=
  ⟨fun h' => h'.elim (fun h' => absurd (h _ (hA (body_in_tight A _ h')) _ (hB hp)) (far_irrefl _)) id,
    Or.inr⟩

end Comp

noncomputable section Ray

/-- Where zone `R` sits. -/
def zR : ℤ × ℤ := ZoneBank.dz (tg (geo δ disp)) 1

lemma loop_mem (s : (loop δ disp).S) {q : ℤ × ℤ} (hq : q ∈ (PathStage.stage (geo δ disp).toS2).tight) :
    q ∈ (loop δ disp).body s ↔ q ∈ (PathStage.stage (geo δ disp).toS2).body s.2 := by
  unfold LoopInst.loop GlobalLoop.g
  exact seq_mem_B _ hq

lemma zone_mem (st : St) {q : ℤ × ℤ} (hq : q ∈ rest G₀) :
    q ∈ zone.body ((), st) ↔ q ∈ (core G₀).body st := by
  unfold ZoneModule.zone ZoneStage.zone
  exact seq_mem_B _ hq

/-- **Register `R`'s cells are private.** A cell in `R`'s resting region is in the loop's
    picture body exactly when it is in `R`'s train. -/
lemma body_R (zs : Reg → St) {p : ℤ × ℤ} (hp : p - zR δ disp ∈ rest G₀) :
    p ∈ (loop δ disp).body (LoopSem.sst δ disp zs) ↔ p - zR δ disp ∈ (core G₀).body (zs .R) := by
  have hZ : p ∈ (ZoneBank.Zz (tg (geo δ disp)) 1).tight := Or.inr hp
  have h01 : p ∈ (ZoneBank.Z01 (tg (geo δ disp))).tight := Or.inr hZ
  have h012 : p ∈ (ZoneBank.Z012 (tg (geo δ disp))).tight := Or.inl h01
  have hmid : p ∈ (ZoneBank.mid (tg (geo δ disp))).tight := Or.inl h012
  have hFM : p ∈ (ZonePath.FM (tg (geo δ disp))).tight := Or.inr hmid
  have hzp : p ∈ (zonePath (tg (geo δ disp))).tight := Or.inl hFM
  have hS2 : p ∈ (PathStage.stage (geo δ disp).toS2).tight := Or.inl hzp
  exact (loop_mem δ disp _ hS2).trans <| (par_mem_A _ hzp).trans <| (seq_mem_A _ hFM).trans <|
    (seq_mem_B _ hmid).trans <| (par_mem_A _ h012).trans <| (par_mem_A _ h01).trans <|
    (par_mem_B _ hZ).trans (zone_mem _ hp)

/-- No input ship reaches the second stage's region. -/
lemma not_sig (x : Fin (6 + w δ disp) → Bool) {p : ℤ × ℤ} (hp : p ∈ (PathStage.stage (geo δ disp).toS2).tight) :
    p ∉ sig (loop δ disp).inp x := by
  intro h
  obtain ⟨i, -, hq⟩ := mem_signals.1 (Finset.mem_coe.1 h)
  have hP : p ∈ boxSet (ControlStage.Fpar (geo δ disp)).procs :=
    lgate_ship_procs (ControlStage.Fpar (geo δ disp)) (ControlStage.ι (geo δ disp) i) _ rfl hq
  exact far_irrefl _ (GlobalLoop.procs_far_tight (geo δ disp) _ hP _ hp)

/-- The ray's direction. -/
def rdir : ℤ × ℤ := (3, 3)

lemma ray_rest (j : ℕ) : ((3 * (j : ℤ), 3 * (j : ℤ)) : ℤ × ℤ) ∈ rest G₀ := by
  refine ⟨?_, ?_⟩
  · simp only [Geo.strip, Set.mem_setOf_eq, dg, Register.lane, Geo.σL, G₀, coreσ, coreD]; omega
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · right; simp [obox]
    · left; simp only; omega

lemma block_00 : ((0 : ℤ), (0 : ℤ)) ∈ SL.block := by decide

lemma diag_block (t : ℤ) : ((3 * t, 3 * t) : ℤ × ℤ) ∈ SL.block ↔ t = 0 := by
  constructor
  · intro h; have := block_cells_box _ h; simp only at this; omega
  · rintro rfl; simpa using block_00

/-- **The ray** holds the block of a settled, unbroken `R` at its value. -/
theorem ray (c : Ctl Reg S) (a : Reg → Bool) (zs : Reg → St) (jk : LoopSem.Jk δ disp)
    (hv : ∀ r, Valid G₀ (zs r)) (hs : Settled (zs .R)) (hb : (zs .R).reg.broken = false) (j : ℕ) :
    zR δ disp + (j : ℤ) • rdir ∈ sig (loop δ disp).inp (LoopSem.sx δ disp c a jk) ∪
      (loop δ disp).body (LoopSem.sst δ disp zs) ↔ j = (zs .R).reg.val := by
  have e : zR δ disp + (j : ℤ) • rdir - zR δ disp = (3 * (j : ℤ), 3 * (j : ℤ)) := by
    ext <;> simp [rdir] <;> ring
  have hr : zR δ disp + (j : ℤ) • rdir - zR δ disp ∈ rest G₀ := e ▸ ray_rest j
  have hS2 : zR δ disp + (j : ℤ) • rdir ∈ (PathStage.stage (geo δ disp).toS2).tight :=
    Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr hr))))))
  rw [Set.mem_union, body_R δ disp zs hr, e]
  simp only [not_sig δ disp _ hS2, false_or]
  have hf := fin_of_reg G₀ (hv .R) hb
  rw [show (core G₀).body (zs .R) = body G₀ (zs .R) from rfl, body_valid G₀ (hv .R),
    table.cfgAt_done (zs .R).gs (zs .R).s (zs .R).n blk _ hf (zs .R).τ hs]
  simp only [Table.con, bpos, Finset.mem_coe, mem_tr, cells_blk]
  constructor
  · rintro ⟨q, hq, hqe⟩
    have h1 : q = (3 * ((j : ℤ) - (zs .R).reg.val), 3 * ((j : ℤ) - (zs .R).reg.val)) := by
      rw [Prod.ext_iff] at hqe ⊢; simp only [Prod.fst_add, Prod.snd_add] at hqe; constructor <;> linarith [hqe.1, hqe.2]
    rw [h1, diag_block] at hq
    omega
  · rintro rfl
    exact ⟨(0, 0), block_00, by simp⟩

end Ray

noncomputable section Init

/-- A zone's cells in place: its feed and its register's train. -/
def zcells (d : ℤ × ℤ) (st : St) : Set (ℤ × ℤ) :=
  shift ((feed.body : Set (ℤ × ℤ)) ∪ (core G₀).body st) d

/-- **The loop's cells**: the static tiles, and the three zones. -/
lemma body_eq (zs : Reg → St) :
    (loop δ disp).body (LoopSem.sst δ disp zs) =
      ((ControlStage.Fpar (geo δ disp)).body : Set (ℤ × ℤ)) ∪
        (((((Fan.bus (tg (geo δ disp))).1.body : Set (ℤ × ℤ)) ∪
          (((zcells (ZoneBank.dz (tg (geo δ disp)) 0) (zs .L) ∪ zcells (ZoneBank.dz (tg (geo δ disp)) 1) (zs .R)) ∪
            zcells (ZoneBank.dz (tg (geo δ disp)) 2) (zs .S)) ∪ ((ZoneBank.tmBus (tg (geo δ disp))).1.body : Set (ℤ × ℤ)))) ∪
          ((ReturnBus.bus (tg (geo δ disp))).1.body : Set (ℤ × ℤ))) ∪
          ((PathStage.loopGeo (geo δ disp).toS2).bus.1.body : Set (ℤ × ℤ))) := rfl

lemma core_fresh (v : ℕ) :
    (core G₀).body (fresh v) = ((SL.block.image (· + bpos (v : ℤ)) : GameState) : Set (ℤ × ℤ)) := by
  rw [show (core G₀).body (fresh v) = body G₀ (fresh v) from rfl, body_valid G₀ (fresh_valid v)]
  show ((tr (table.cells blk) (bpos (v : ℤ)) : GameState) : Set (ℤ × ℤ)) = _
  rw [cells_blk]; rfl

lemma zcells_fresh (d : ℤ × ℤ) (v : ℕ) :
    zcells d (fresh v) = ((feed.body.image (· + d) : GameState) : Set (ℤ × ℤ)) ∪
      ((SL.block.image (· + (d + (v : ℤ) • rdir)) : GameState) : Set (ℤ × ℤ)) := by
  rw [zcells, core_fresh, shift_union, shift_coe, shift_coe, Finset.image_image]
  congr 3
  funext q
  simp only [Function.comp_apply, bpos, rdir]
  ext <;> simp <;> ring

/-- The register states at the start: `R` holds `v`, the others `0`. -/
def zs₀ (v : ℕ) : Reg → St := fun r => fresh (if r = .R then v else 0)

/-- The tiles of the loop, which never change. -/
def statics : GameState :=
  (ControlStage.Fpar (geo δ disp)).body ∪ (Fan.bus (tg (geo δ disp))).1.body ∪
    feed.body.image (· + ZoneBank.dz (tg (geo δ disp)) 0) ∪
    feed.body.image (· + ZoneBank.dz (tg (geo δ disp)) 1) ∪
    feed.body.image (· + ZoneBank.dz (tg (geo δ disp)) 2) ∪
    (ZoneBank.tmBus (tg (geo δ disp))).1.body ∪ (ReturnBus.bus (tg (geo δ disp))).1.body ∪
    (PathStage.loopGeo (geo δ disp).toS2).bus.1.body

/-- The fixed part of the start pattern: the tiles and the registers `L` and `S` at `0`. -/
def core₀ : GameState :=
  statics δ disp ∪ SL.block.image (· + (ZoneBank.dz (tg (geo δ disp)) 0 + (0 : ℤ) • rdir)) ∪
    SL.block.image (· + (ZoneBank.dz (tg (geo δ disp)) 2 + (0 : ℤ) • rdir))

/-- The junk at the start. -/
def j₀ : LoopSem.Jk δ disp := fun _ => false

/-- The signals at the start in control state `run s`. -/
def hd (s : S) : GameState := signals (loop δ disp).inp (LoopSem.sx δ disp (.run s) (fun _ => false) (j₀ δ disp))

/-- **The start pattern.** -/
theorem init (s : S) (v : ℕ) :
    sig (loop δ disp).inp (LoopSem.sx δ disp (.run s) (fun _ => false) (j₀ δ disp)) ∪
        (loop δ disp).body (LoopSem.sst δ disp (zs₀ v)) =
      ((core₀ δ disp ∪ hd δ disp s ∪ SL.block.image (· + (zR δ disp + (v : ℤ) • rdir)) : GameState) :
        Set (ℤ × ℤ)) := by
  rw [body_eq]
  simp only [zs₀, show (Reg.L = Reg.R) = False by simp, show (Reg.S = Reg.R) = False by simp,
    if_false, if_true, zcells_fresh]
  unfold core₀ statics hd zR
  simp only [sig, Finset.coe_union, Nat.cast_zero]
  ac_rfl

end Init

end Readout
