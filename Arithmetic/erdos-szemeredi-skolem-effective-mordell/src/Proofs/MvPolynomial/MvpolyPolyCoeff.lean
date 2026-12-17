module
public import Proofs.NumberField.NumberFieldMatrixFinrank16

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs109

open MvPolynomial aux_sym_5167.aux_sym_6953

def mvpolyPolyCoeffDef_25 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (auxDef_4242 g * (q.natDegree - i))) ∧
      ∀ τ, AuxNs1421 τ →
        (q.map (aeval (R := ℚ) (matrixComplexDef_138 M τ)).toRingHom).eval (auxDef_8630 M τ f) = 0

def auxDef_6915 : Prop :=
  mvpolyPolyCoeffDef_25 → auxDef_6643

end aux_sym_5167.aux_sym_6953.AuxNs109
