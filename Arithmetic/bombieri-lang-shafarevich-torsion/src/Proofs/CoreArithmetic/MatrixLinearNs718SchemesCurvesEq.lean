import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.CoreArithmetic.MatrixLinearNs718CoreArithmeticNe
import Proofs.PolynomialRings.MatrixLinearNs718PolynomialRingsEqPart2

open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K.MatrixLinearNs718

theorem schemes_curves_eq_lem_2 : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), MatrixLinearNs1282 Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : MatrixLinearNs1568 (Fin g) (R g), σ (CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)) / c) = CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, SchemesCurvesNs286.IsCoreArithmeticPropPred12 (fun t : ℚ => ex t) (fun a => CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a) / c) σ N U ∧
        ∀ l ∈ PolynomialRingsNs410.MatrixLinearNs2444 (Fin g), ∃ l' ∈ PolynomialRingsNs410.MatrixLinearNs2444 (Fin g), U l = l + 32 • l' :=
  matrix_computable_ne_zero_lem (core_arithmetic_ne_zero_of_computable_lem.imp fun _ h g r => h.2 g r ℂ)

end CoreArithmeticNs1650.K.MatrixLinearNs718

end
