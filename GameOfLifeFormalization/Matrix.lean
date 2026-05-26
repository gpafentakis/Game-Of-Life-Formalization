import GameOfLifeFormalization.Basic
import Mathlib


def GameMatrix := ℤ × ℤ → Bool

def toMatrix (s : GameState) : GameMatrix :=
  fun p => decide (p ∈ s)
def liveNeighborsMatrix (m : ℤ × ℤ → Bool) (i j : ℤ) : ℕ :=
  (neighborOffsets.filter fun d => m (i + d.1, j + d.2)).length
def matrixStep (m : ℤ × ℤ → Bool) : ℤ × ℤ → Bool :=
  fun (i, j) =>
    let n := liveNeighborsMatrix m i j
    if m (i, j) then n == 2 || n == 3 else n == 3
lemma SameNeighborsMatrixAndFinset (s : GameState) (p : ℤ × ℤ) :
 (liveNeighbors s p.1 p.2 ) = (liveNeighborsMatrix (toMatrix s) p.1 p.2) := by
unfold toMatrix
rw [liveNeighbors,liveNeighborsMatrix]

lemma neighbour_exists (s : GameState) (p : ℤ × ℤ) :
    liveNeighbors s p.1 p.2 > 0 →
    ∃ d ∈ neighborOffsets, (p.1 + d.1, p.2 + d.2) ∈ s := by
  unfold liveNeighbors
  aesop

theorem step_eq_matrixStep (s : GameState) (p : ℤ × ℤ) :
  decide (p ∈ step s) ↔ (matrixStep (toMatrix s) p = true) := by
  obtain ⟨i, j⟩ := p
  simp only [step ,matrixStep,toMatrix,Finset.mem_filter,decide_eq_true_eq]
  constructor
  · intro ⟨hcandidates, hcondition⟩
    simpa using hcondition
  · intro h
    have hcandidates : (i, j) ∈ s.biUnion (fun (a, b) =>
    {(a, b)} ∪ (neighborOffsets.map (fun p => (a + p.1, b + p.2))).toFinset) := by
      rw [←SameNeighborsMatrixAndFinset s (i,j)] at h
      split_ifs at h with hifs
      case pos =>
        grind
      case neg =>
        simp only
        have h_has_neighbour := neighbour_exists s (i, j) (by grind)
        obtain ⟨d, hd_offset, hd_alive⟩ := h_has_neighbour
        simp
        have h_final : (-d.1, -d.2) ∈ neighborOffsets := by
          fin_cases hd_offset <;> decide
        grind
    exact ⟨hcandidates, by simpa using h⟩

lemma toMatrix_translate (s : GameState) (d : ℤ × ℤ) :
    toMatrix (s.image (· + d)) = fun p => toMatrix s (p - d) := by
    funext p
    simp [toMatrix]
    ring_nf

lemma toMatrix_injective : Function.Injective toMatrix := by
  intros s t h
  ext p
  have hi := congr_fun h p
  simp only [toMatrix, decide_eq_decide] at hi
  exact hi

lemma matrixStep_translate (m : GameMatrix) (d : ℤ × ℤ) :
    matrixStep (fun p => m (p - d)) = fun p => matrixStep m (p - d) := by
  ext p
  simp [matrixStep, liveNeighborsMatrix]
  simp [Prod.sub_def]
  ring_nf


lemma toMatrix_step (s : GameState) :
    toMatrix (step s) = matrixStep (toMatrix s)  := by
  funext p
  rw [Bool.eq_iff_iff]
  have := step_eq_matrixStep s p
  exact this

lemma toMatrix_union (s t : GameState) :
    toMatrix (s ∪ t) = fun p => toMatrix s p || toMatrix t p := by
  funext p; simp [toMatrix, Finset.mem_union, Bool.decide_or]
