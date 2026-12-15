module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixMatrixEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeLineCoreArithmeticEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.MatrixLinearNs370DataInj48
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMatrixPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_prop_of_matrix_det_lem_26 (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.ArtinGaloisNs846 ω)
    (hc : w.artinGaloisDef_1328 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, NumberField.house ((submoduleZmodDef_2 v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * (p.1 : 𝓞 L) + submoduleZmodDef_2 v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (h_le_hyp_10888 : 1 ≤ Hn) (diff_on_diff_exists_lem_8 : Real.log Hn ≤ S) (h_eq_hyp_7622 : ht p ≤ Real.log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.artinGaloisDef_1328 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.ConvexMeasureNs2124 δ fun P => ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, ∀ nd : Fin k → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
        (∀ v, IsMatrixMatrixEqPred14 (w.ι P hP) (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ s : OnePoint (PrimeZmodPrimeStruct P), s ∉ Set.range nd →
        (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * (p.2 : PrimeZmodPrimeStruct P) = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * (p.1 : PrimeZmodPrimeStruct P) → ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F,
          dist (w.zmodZmodDef P x) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.zmodZmodDef P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem| := by
  exact ArtinGaloisNs1358.artin_galois_prop_of_matrix_det_lem_18 w ω hS hω hc hδ hδ₁ submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap hH hp hoff h_le_hyp_10888 diff_on_diff_exists_lem_8 h_eq_hyp_7622 hy hρ hB
    hΛ

end AnalyticZeroFree.Field.Quantitative
