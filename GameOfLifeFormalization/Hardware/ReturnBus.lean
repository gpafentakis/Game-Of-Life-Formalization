import GameOfLifeFormalization.Hardware.Answer
import GameOfLifeFormalization.Hardware.TokenReturn

noncomputable section

/-!
# The ret stage

Six lanes (`Bus.lanes`): the answers of zones 0–2 (`Answer`, out on lanes `2 − z` at lag 2) and the
token tails (`TokenReturn`, out at `P_z` at lag 0), all of latency `retLatency + 2 xo + 2 Lg`. They
are far apart: tails end above the answers' highest row `r₂Row − 150` (`xo ≥ xoMin`), and answers
below it lie west of 0 or east of their columns `xv z ≥ xo + 4000`.
-/

set_option linter.unusedVariables false

namespace ReturnBus

open LGate LGate.Piece Loop

variable (G : TokenReturn.Geo)

/-- The answers' parameters. -/
def A : Answer.Geo := ⟨G.xo, G.Lg, G.hxo, G.hLg⟩

/-- **Answers and tails are far apart.** -/
lemma cross_sep (a b : Fin 3) : BoxesSep ((A G).coarse a) (G.coarse b) := by
  layout_close [Answer.Geo.coarse, TokenReturn.Geo.coarse, A]

/-- Lane `i` of the stage. -/
def lane (i : Fin 6) : Piece :=
  if h : (i : ℕ) < 3 then (A G).lane ⟨i, h⟩ else G.lane ⟨i - 3, by omega⟩

/-- Envelope of lane `i`. -/
def E (i : Fin 6) : List BoundingBox :=
  if h : (i : ℕ) < 3 then (A G).coarse ⟨i, h⟩ else G.coarse ⟨i - 3, by omega⟩

/-- The latency of the stage. -/
def L : ℕ := Answer.retLatency + 2 * G.xo + 2 * G.Lg

lemma lane_latency (i : Fin 6) : (lane G i).g.latency = L G := by
  unfold lane L; split
  exacts [((A G).laneSpec _).latency, (G.laneSpec _).latency]

lemma lane_cov (i : Fin 6) : Covered (lane G i).g.tight (E G i) ∧ Covered (lane G i).g.procs (E G i) := by
  unfold lane E; split
  · exact ⟨((A G).lane _).hT.trans (((A G).lane_tiles _).trans ((A G).tiles_coarse _)),
      ((A G).lane _).hP.trans ((A G).laneSpec _).P⟩
  · exact ⟨(G.lane _).hT.trans ((G.lane_tiles _).trans (G.tiles_coarse _)), (G.lane _).hP.trans (G.laneSpec _).P⟩

lemma E_sep (i j : Fin 6) (h : i < j) : BoxesSep (E G i) (E G j) := by
  have hij : (i : ℕ) < j := h
  unfold E
  split <;> split
  · exact (A G).coarse_sep _ _ (by show (i : ℕ) < j; omega)
  · exact cross_sep G _ _
  · omega
  · exact G.coarse_sep _ _ (by show (i : ℕ) - 3 < (j : ℕ) - 3; omega)

/-- **The ret stage.** -/
def bus : {g : LGate 6 6 // IsBus (fun i => (lane G i).g) (fun i => (lane G i).T) (E G) (L G) g} :=
  lanes 6 (fun i => (lane G i).g) (fun i => (lane G i).T) (E G) (L G) (lane_latency G)
    (fun i => (lane G i).hfn) (fun i => (lane G i).hper) (lane_cov G) (fun i => (lane G i).hT)
    (E_sep G)

end ReturnBus
