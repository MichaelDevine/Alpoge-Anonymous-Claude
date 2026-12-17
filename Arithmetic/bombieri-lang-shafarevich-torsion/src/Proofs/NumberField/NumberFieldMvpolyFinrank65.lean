module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly32

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def numberFieldMvpolyFinrankDef_47 : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), mvpolyDef_47 G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, auxDef_10038 x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (prodDef_24 x) ≤ idealLogSumDef_2 x + ε * sumDef_78 x + log |(discr F : ℝ)| + C

def auxDef_8381 : Prop := aux_sym_4157.auxDef_11775 → numberFieldMvpolyFinrankDef_47

end aux_sym_5167.AuxNs1607
