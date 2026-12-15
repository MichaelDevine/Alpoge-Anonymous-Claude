import Proofs.ArtinGalois.CoreArithmeticNs2522AbsStruct18Part2
import Proofs.CoreArithmetic.CoreArithmeticUnitPart9
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmetic52

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open CoreArithmeticNs120

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def IsMatrixSumExistsPred16 : Prop :=
  ∀ e C, WittSubspaceNs424.PolynomialRingsNs780 e C → ∀ (K : schemesCurvesDef_174) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (coreArithmeticDef_110 β δ) →
      (∀ x ∈ coreArithmeticDef_1092 T e C δ b, ∃ A : SchemesCurvesStruct128 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A ∧
        CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) ∧
        ∀ A : SchemesCurvesStruct128 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A → ∃ x ∈ coreArithmeticDef_1092 T e C δ b,
          CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A

end CoreArithmeticNs2522.CoreArithmeticNs1526
