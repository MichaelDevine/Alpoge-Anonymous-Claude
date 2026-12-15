import Proofs.ArtinGalois.CoreArithmeticNs2522AbsStruct18Part2
import Proofs.CoreArithmetic.CoreArithmeticUnitPart9
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmetic52
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsStruct432

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open Finset CoreArithmeticNs120

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def IsMatrixSumExistsPred24 : Prop :=
  ∀ e C, WittSubspaceNs424.PolynomialRingsNs780 e C → ∀ (K : schemesCurvesDef_174) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (coreArithmeticDef_110 β δ) →
      (∀ x ∈ coreArithmeticDef_612 T δ e C b, ∃ A : SchemesCurvesStruct128 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A ∧
        CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) ∧
        (∀ A : SchemesCurvesStruct128 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A → ∃ x ∈ coreArithmeticDef_612 T δ e C b,
          CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) ∧
          ∀ x ∈ coreArithmeticDef_612 T δ e C b, ∀ y ∈ coreArithmeticDef_612 T δ e C b, ∀ A B : SchemesCurvesStruct128 K,
            CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A → CoreArithmeticNs3336 (y.core_arithmetic_eq_lem_110 β) B → Isomorphic A B → x = y

end CoreArithmeticNs2522.CoreArithmeticNs1526
