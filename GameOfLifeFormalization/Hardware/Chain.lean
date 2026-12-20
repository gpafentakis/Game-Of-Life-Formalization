import GameOfLifeFormalization.Hardware.Bend
import GameOfLifeFormalization.Hardware.Envelope

/-!
# Chains: single lanes from pieces, with parameters

A *piece* is a one-lane identity gate with envelopes for bodies (`T`) and work (`P`), period
dividing 60 and latency `0 mod 60`. `chain a l h` joins pieces by wires of `M` periods (`15 ∣ M`)
under box conditions between envelopes only (`Piece.Cond`, linear in parameters); its latency is the
sum and its envelopes the concatenations (`Piece.cat`).
-/

namespace LGate

/-- A one-lane identity gate with envelopes, on the kit's clock. -/
structure Piece extends EGate 1 1 where
  hper : g.period ∣ Kit.period
  hlat : Kit.period ∣ g.latency
  hfn  : g.fn = id

namespace Piece

/-- The wire of `M` periods after `a`. -/
def cor (a : Piece) (M : ℕ) : BoundingBox := (a.g.out 0).corridor M

/-- What joining `a` to `b` by a wire of `M` periods needs. -/
def Cond (a : Piece) (M : ℕ) (b : Piece) : Prop :=
  Kit.ships ∣ M ∧ 0 < M ∧ (a.g.out 0).advance M = b.g.inp 0 ∧
  BoxesSep a.T b.T ∧ BoxesSep a.P b.T ∧ BoxesSep a.T b.P ∧
  BoxesSep a.T [a.cor M] ∧ BoxesSep [a.cor M] b.T

lemma fin1 (j : Fin 1) : j = 0 := Subsingleton.elim _ _

/-- The seq spec of a joint. -/
def spec (a : Piece) (M : ℕ) (b : Piece) (h : a.Cond M b) : SeqSpec a.g b.g where
  M := M
  hM := h.2.1
  wire j := by rw [fin1 j]; exact h.2.2.1
  div₂₁ := b.hper.trans a.hlat
  div₁M := a.hper.trans (by obtain ⟨t, ht⟩ := h.1; exact ⟨t, by (simp only [consts] at *; omega)⟩)
  div₂M := b.hper.trans (by obtain ⟨t, ht⟩ := h.1; exact ⟨t, by (simp only [consts] at *; omega)⟩)
  div₁₂ := a.hper.trans b.hlat
  sep_bodies := BoxesSep.of_covered a.hT b.hT h.2.2.2.1
  sep_proc₁ := BoxesSep.of_covered a.hP b.hT h.2.2.2.2.1
  sep_proc₂ := BoxesSep.of_covered a.hT b.hP h.2.2.2.2.2.1
  sep_w₁ j := by rw [fin1 j]; exact BoxesSep.of_covered a.hT (Covered.refl _) h.2.2.2.2.2.2.1
  sep_w₂ j := by rw [fin1 j]; exact BoxesSep.of_covered (Covered.refl _) b.hT h.2.2.2.2.2.2.2
  sep_ww i j hij := absurd (Subsingleton.elim i j) hij

/-- **`a`, a wire of `M` periods, then `b`.** -/
def cat (a : Piece) (M : ℕ) (b : Piece) (h : a.Cond M b) : Piece where
  g := a.g.seq b.g (a.spec M b h)
  T := a.T ++ b.T
  P := a.P ++ a.T ++ [a.cor M] ++ b.T ++ b.P
  hT := seq_tight_covered _ a.hT b.hT
  hP := seq_procs_covered _ a.hT a.hP b.hT b.hP fun j => by rw [fin1 j]; exact Covered.refl _
  hper := by rw [seq_period]; exact Nat.lcm_dvd a.hper b.hper
  hlat := by
    rw [seq_latency]
    have : Kit.period ∣ 4 * M := by obtain ⟨t, ht⟩ := h.1; exact ⟨t, by (simp only [consts] at *; omega)⟩
    exact dvd_add (dvd_add a.hlat this) b.hlat
  hfn := by rw [seq_fn, a.hfn, b.hfn]; rfl

@[simp] lemma cat_inp (a : Piece) (M : ℕ) (b : Piece) (h) : (a.cat M b h).g.inp 0 = a.g.inp 0 := rfl
@[simp] lemma cat_out (a : Piece) (M : ℕ) (b : Piece) (h) : (a.cat M b h).g.out 0 = b.g.out 0 := rfl
@[simp] lemma cat_latency (a : Piece) (M : ℕ) (b : Piece) (h) :
    (a.cat M b h).g.latency = a.g.latency + 4 * M + b.g.latency := rfl
@[simp] lemma cat_T (a : Piece) (M : ℕ) (b : Piece) (h) : (a.cat M b h).T = a.T ++ b.T := rfl
@[simp] lemma cat_P (a : Piece) (M : ℕ) (b : Piece) (h) :
    (a.cat M b h).P = a.P ++ a.T ++ [a.cor M] ++ b.T ++ b.P := rfl

/-- **A piece moved by `d`.** -/
def translate (a : Piece) (d : ℤ × ℤ) : Piece :=
  { a.toEGate.translate d with hper := a.hper, hlat := a.hlat, hfn := a.hfn }

@[simp] lemma translate_g (a : Piece) (d : ℤ × ℤ) : (a.translate d).g = a.g.translate d := rfl
@[simp] lemma translate_T (a : Piece) (d : ℤ × ℤ) : (a.translate d).T = a.T.map (·.translate d) :=
  rfl
@[simp] lemma translate_P (a : Piece) (d : ℤ × ℤ) : (a.translate d).P = a.P.map (·.translate d) :=
  rfl

/-- A bare wire of `n` periods from `p` (`15 ∣ n`), as a piece. -/
def ray (p : Port) (n : ℕ) (hn : Kit.ships ≤ n) (h15 : Kit.ships ∣ n) : Piece where
  g := LGate.rayL p n (by (simp only [consts] at *; omega))
  T := []
  P := [p.corridor n]
  hT := fun b hb => by simp [LGate.rayL] at hb
  hP := Covered.refl _
  hper := by simp [LGate.rayL]
  hlat := by show Kit.period ∣ 4 * n; obtain ⟨t, ht⟩ := h15; exact ⟨t, by (simp only [consts] at *; omega)⟩
  hfn := rfl

@[simp] lemma ray_inp (p : Port) (n hn h15) : (ray p n hn h15).g.inp 0 = p := rfl
@[simp] lemma ray_out (p : Port) (n hn h15) : (ray p n hn h15).g.out 0 = p.advance n := rfl
@[simp] lemma ray_latency (p : Port) (n hn h15) : (ray p n hn h15).g.latency = 4 * n := rfl
@[simp] lemma ray_T (p : Port) (n hn h15) : (ray p n hn h15).T = [] := rfl
@[simp] lemma ray_P (p : Port) (n hn h15) : (ray p n hn h15).P = [p.corridor n] := rfl

end Piece

end LGate
