module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly32

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def numberFieldFinrankDef : Prop :=
  ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), auxDef_10038 x →
    sumDef_78 x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (prodDef_24 x) - idealLogSumDef_2 x) +
      10 * k ^ 2 * idealLogSumDef_2 x + C * finrank ℚ F

end aux_sym_5167.AuxNs1607
