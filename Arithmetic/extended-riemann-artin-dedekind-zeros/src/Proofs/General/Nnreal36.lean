module

public import Proofs.Measure.MeasureZmodNnreal19

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs386

open aux_sym_10207.aux_sym_5838

variable {σ : Type}

def auxDef_5890 (P : σ → aux_sym_2427) : σ ⊕ σ → aux_sym_2427 :=
  Sum.elim (nnrealDef_179 2 (nnrealDef_87 (1 / 2) P)) (nnrealDef_179 2 (nnrealDef_34 (1 / 2) P))

def nnrealDef_78 (h₀ : ℕ) (P : σ → aux_sym_2427) : σ × Fin (2 ^ h₀) → aux_sym_2427 := fun x j k =>
  min 1 ((2 : ℝ≥0) ^ h₀ * P x.1 j k - (x.2 : ℕ))

def nnrealDef_14 (h₀ : ℕ) (P : σ → aux_sym_2427) : σ × Fin (2 ^ h₀) → aux_sym_2427 := fun x j k =>
  if ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * P x.1 j k then 1 else 0

end aux_sym_10207.AuxNs200.AuxNs386
