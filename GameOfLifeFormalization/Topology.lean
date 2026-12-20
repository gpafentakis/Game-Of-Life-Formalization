import GameOfLifeFormalization.LifeInfinite
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.Int.Star

/-!
# Symmetries of the rule

`step_image_of`: Life commutes with every lattice bijection that permutes the neighbour offsets.
Translations (`iterate_step_translate`), the quarter turns (`iterate_step_rotate90`, `…180`, `…270`)
and mirrors are instances.
-/

/-- **Life commutes with every lattice bijection `φ` that carries neighbourhoods to
neighbourhoods**: `φ (p + d) = φ p + ψ d` with `ψ` permuting the neighbour offsets.
Translations, rotations and mirrors are all of this kind. -/
theorem step_image_of (φ : ℤ × ℤ ≃ ℤ × ℤ) (ψ : ℤ × ℤ → ℤ × ℤ)
    (hφ : ∀ p d, φ (p + d) = φ p + ψ d) (hψ : (neighborOffsets.map ψ).Perm neighborOffsets)
    (s : GameState) (k : ℕ) : step^[k] (s.image φ) = (step^[k] s).image φ := by
  have hmem : ∀ s : GameState, ∀ p, φ p ∈ s.image φ ↔ p ∈ s := fun s p => by
    rw [Finset.mem_image]; exact ⟨fun ⟨q, hq, h⟩ => φ.injective h ▸ hq, fun h => ⟨p, h, rfl⟩⟩
  have hn : ∀ s : GameState, ∀ p,
      liveNeighbors (s.image φ) (φ p).1 (φ p).2 = liveNeighbors s p.1 p.2 := fun s p => by
    unfold liveNeighbors
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, ← hψ.countP_eq,
      List.countP_map]
    congr 1; funext d
    simp only [Function.comp_apply, decide_eq_decide]
    exact (congrArg (· ∈ s.image φ) (hφ p d)).to_iff.symm.trans (hmem s (p + d))
  refine (Function.Semiconj.iterate_right (f := (·.image φ)) (fun s => ?_) k s).symm
  ext q
  obtain ⟨p, rfl⟩ := φ.surjective q
  rw [hmem, LifeSet.mem_step, LifeSet.mem_step, hmem, hn]

lemma iterate_step_translate (s : GameState) (d : ℤ × ℤ) (k : ℕ) :
    step^[k] (s.image (· + d)) = (step^[k] s).image (· + d) :=
  step_image_of (Equiv.addRight d) id (fun p q => add_right_comm p q d) (by simp) s k

/-- A linear symmetry: `ψ = φ`. -/
lemma step_image_lin (f g : ℤ × ℤ → ℤ × ℤ) (h₁ : ∀ p, g (f p) = p) (h₂ : ∀ p, f (g p) = p)
    (hf : ∀ p d, f (p + d) = f p + f d) (hp : (neighborOffsets.map f).Perm neighborOffsets)
    (s : GameState) (k : ℕ) : step^[k] (s.image f) = (step^[k] s).image f :=
  step_image_of ⟨f, g, h₁, h₂⟩ f hf hp s k

lemma iterate_step_rotate90 (s : GameState) (k : ℕ) :
    step^[k] (s.image (fun p : ℤ × ℤ => (-p.2, p.1))) = (step^[k] s).image (fun p => (-p.2, p.1)) :=
  step_image_lin _ (fun p => (p.2, -p.1)) (fun _ => by simp) (fun _ => by simp)
    (fun _ _ => by ext <;> simp; ring) (by decide) s k

lemma iterate_step_rotate180 (s : GameState) (k : ℕ) :
    step^[k] (s.image (fun p : ℤ × ℤ => (-p.1, -p.2))) = (step^[k] s).image (fun p => (-p.1, -p.2)) :=
  step_image_lin _ (fun p => (-p.1, -p.2)) (fun _ => by simp) (fun _ => by simp)
    (fun _ _ => by ext <;> simp <;> ring)
    (by decide) s k

lemma iterate_step_rotate270 (s : GameState) (k : ℕ) :
    step^[k] (s.image (fun p : ℤ × ℤ => (p.2, -p.1))) = (step^[k] s).image (fun p => (p.2, -p.1)) :=
  step_image_lin _ (fun p => (-p.2, p.1)) (fun _ => by simp) (fun _ => by simp)
    (fun _ _ => by ext <;> simp; ring) (by decide) s k

def chebyshevDist (p q : ℤ × ℤ) : ℕ := (|p.1 - q.1|).toNat.max (|p.2 - q.2|).toNat

lemma step_contained_in_neighborhood (s : GameState) (p : ℤ × ℤ) (hp : p ∈ step s) :
    ∃ q ∈ s, chebyshevDist p q ≤ 1 := by
  simp only [step, Finset.mem_filter] at hp
  obtain ⟨hcand, _⟩ := hp
  simp only [Finset.mem_biUnion] at hcand
  obtain ⟨⟨a, b⟩, hab, hpab⟩ := hcand
  simp only [Finset.mem_union, Finset.mem_singleton,
             List.mem_toFinset] at hpab
  cases hpab with
  | inl h =>
    exact ⟨(a, b), hab, by simp [chebyshevDist, h]⟩
  | inr h =>
    rw [List.mem_map] at h
    obtain ⟨d, hd, hpd⟩ := h
    refine ⟨(a, b), hab, ?_⟩
    rw [← hpd]
    unfold chebyshevDist
    fin_cases hd <;> simp_all
