module

public import Proofs.General.ExpLogSqrt5
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1388

open aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

abbrev auxDef_13032 (m r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (m + 1) // 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m}

def aux_sym_2046 {m r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) : AuxNs5398 m r Λ ⊕ auxDef_13032 m r Λ → ℤ → ℕ :=
  Sum.elim (auxDef_4350 f) (fun i => auxDef_13315 m f i.1)

end aux_sym_10207.AuxNs259.AuxNs1388
