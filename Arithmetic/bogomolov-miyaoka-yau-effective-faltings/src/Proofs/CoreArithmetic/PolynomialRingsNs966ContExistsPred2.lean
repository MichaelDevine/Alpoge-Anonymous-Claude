import Proofs.ArtinGalois.MilnorWoodInjStruct
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open MatrixLinearNs110
open Hyperbolic (Space2)

def IsContExistsPred2 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (y : X → Space2 (d + 2))
  (b : Fin n → Fin (d + 2)) (Λ : X → ℝ), U.IsMatrixLinearEqPred1430 → U.IsContInjEqZeroPred y → U.Indep (fun i x => y x (b i)) 1 →
    ContinuousOn Λ U.Ω → U.EffectiveForm Λ → ∃ g ∈ U.matrix_linear_eventually_lem_2 (Λ + (n + 1 : ℝ) • IsSuppAbsLePred y), g ≠ 0

def IsCoreArithmeticExistsPred6 : Prop := ∀ (n d e : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (y : X → Space2 (d + 2))
  (κ : X → ℝ) (b : Fin n → Fin (d + 2)), U.IsMatrixLinearEqPred1430 → U.IsContInjEqZeroPred y → U.Indep (fun i x => y x (b i)) 1 →
  U.WittSubspaceNs614 y κ → (∀ ε > (0 : ℝ), U.EffectiveForm (κ - IsSuppAbsLePred y + ε • U.α)) → U.EffectiveForm ((e : ℝ) • IsSuppAbsLePred y - U.α) →
    ∀ j : ℕ, ∃ h ∈ U.core_arithmetic_eq_lem_244 ((j + n + 3 : ℝ) • κ - (j : ℝ) • IsSuppAbsLePred y), h ≠ 0

def IsValExistsPred100 : Prop := IsPolynomialRingsPropPred46 fun {_ K} _ _ _ _ {_ _ y _} A U c => ∀ m j : ℕ,
  (∃ h ∈ U.core_arithmetic_eq_lem_244 ((m : ℝ) • A.mvpolyPolyIdealDef U c - (j : ℝ) • IsSuppAbsLePred (PolynomialRingsNs1702.suppCoeffDef y)), h ≠ 0) → ∃ f : K, f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ a,
      O.valuation (y a ^ j * f) ≤ O.valuation (A.coreArithmeticDef_1754 b) ^ m

def IsCoreArithmeticEqPred636 : Prop := CoreArithmeticNs134 → IsNormExistsPred66 → IsAbsExistsPred272 → IsContExistsPred2
def IsCoreArithmeticEqPred436 : Prop := CoreArithmeticNs134 → IsContExistsPred2 → IsCoreArithmeticExistsPred6
def IsCoreArithmeticEqPred2314 : Prop := CoreArithmeticNs134 → IsContEqPred6 → IsPolynomialRingsExistsPred254 → IsPolynomialRingsEqPred1566 → IsValExistsPred100
def IsCoreArithmeticEqPred350 : Prop := IsSumExistsPred128 → PolynomialRingsStruct268 → ArtinGaloisNs760 → ContainsSpecialLinear → ConvexMeasureNs2250 → PolynomialRingsStruct260 → PolynomialRingsNs82 → IsPolynomialRingsExistsPred254 →
  IsPolynomialRingsEqPred1566 → IsValExistsPred100 → IsCoreArithmeticExistsPred6 → AbelianHeightsNs4 → Positivity → InjValStruct

end Arithmetic2.MilnorWood.PolynomialRingsNs966
