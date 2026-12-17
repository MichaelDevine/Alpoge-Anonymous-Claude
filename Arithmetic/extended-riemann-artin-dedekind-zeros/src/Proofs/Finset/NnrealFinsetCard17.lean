module
public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_9833 aux_sym_10207.AuxNs5455

open Classical

def nnrealFinsetCardDef_2 (η β : ℝ) (r h₀ : ℕ) (x : Fin (aux_sym_637 β r + 1) × Fin (2 ^ h₀)) (k : ℤ) : ℕ :=
  ((Finset.range r).filter fun ν =>
    ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * aux_sym_8100 1 η β r (x.1 : ℕ) ν k).card

def auxDef_12306 (β : ℝ) (r h₀ : ℕ) : Type :=
  {x : Fin (aux_sym_637 β r + 1) × Fin (2 ^ h₀) //
    ((x.1 : ℕ) : ℝ) ≤ β * aux_sym_637 β r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70}

instance (β : ℝ) (r h₀ : ℕ) : Fintype (auxDef_12306 β r h₀) := by
  unfold auxDef_12306; infer_instance

instance (β : ℝ) (r h₀ : ℕ) : DecidableEq (auxDef_12306 β r h₀) := by
  unfold auxDef_12306; infer_instance

abbrev auxDef_13603 (Φ : Type) (β : ℝ) (r h₀ : ℕ) : Type := Φ × auxDef_12306 β r h₀

def auxDef_9186 (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : auxDef_13603 Φ β r h₀) : ℤ → ℕ :=
  nnrealFinsetCardDef_2 η β r h₀ α.2.1

def auxDef_1179 (K : ℝ) (n : ℕ) : ℕ := ⌈K * Real.logb 2 n⌉₊

def auxDef_7467 {Φ : Type} {β : ℝ} {r h₀ : ℕ} (φ : Φ) (i : Fin (r + 1)) (x : auxDef_12306 β r h₀) :
    auxDef_13603 Φ β r h₀ × Fin (r + 1) :=
  ((φ, x), ⟨r - i, by omega⟩)

end aux_sym_10207.AuxNs200.AuxNs5531
