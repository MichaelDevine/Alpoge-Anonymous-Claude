module

public import Proofs.Measure.MeasureGaloisNumberField163
public import Proofs.Measure.MeasureZmodPrime88

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def slice (D : ℕ) (Θ : ℝ) (a : ℕ → ℝ → ℝ≥0) (α : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  min 1 (Real.toNNReal ((D : ℝ) * a j μ / Θ - α))

open Classical in
def expNnrealFinsetDef_2 (s : ℕ → ℝ → ℝ≥0) (h η : ℝ) (m : ℕ) : ℤ → ℕ := fun k' =>
  ((Finset.range m).filter fun j =>
    ∀ μ : ℝ, h * Real.exp (k' * η) < μ → μ ≤ h * Real.exp ((k' + 1) * η) → s j μ = 1).card

def aux_sym_2379 (s : ℕ → ℝ → ℝ≥0) (h β₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ∫ μ in Set.Ioc h (h * Real.exp β₀), (s j μ : ℝ) / h

end aux_sym_10207.AuxNs214
