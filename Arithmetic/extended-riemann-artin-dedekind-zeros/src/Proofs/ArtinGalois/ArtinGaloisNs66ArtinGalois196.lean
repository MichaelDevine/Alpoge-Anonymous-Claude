module
public import Proofs.ArtinGalois.ArtinGaloisNs66MatrixLinearExpansion
public import Proofs.CoreArithmetic.PolynomialRingsNs2332MatrixLinearLt
import Proofs.CoreArithmetic.CoreArithmeticNs824ConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2042

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L}
  {S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p} (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S)

def artinGaloisDef_196 : ConvexMeasureNs1422 (primePrimeDef_4 p.1.P) S.R := (ConvexMeasureNs1422.convexMeasureDef_12 (Λ := primePrimeDef_4 p.1.P) (M := S.R))^[Q.b] Q.D.polynomialRingsDef_44

def IsArtinGaloisExistsPred100 : ConvexMeasureNs1422 (primePrimeDef_4 p.1.P) S.R := (ConvexMeasureNs1422.convexMeasureDef_12 (Λ := primePrimeDef_4 p.1.P) (M := S.R))^[Q.b'] Q.E.polynomialRingsDef_44

theorem artin_galois_eq_lem_9952 (v : C) : ∃ s : PrimeZmodPrimeStruct p.1.P,
    (primePrimeDef_4 p.1.P).up Q.b (s : OnePoint (PrimeZmodPrimeStruct p.1.P)) = Q.D.IsConvexMeasureExistsPred2 v ∧
      (primePrimeDef_4 p.1.P).up Q.b' (s : OnePoint (PrimeZmodPrimeStruct p.1.P)) = Q.E.IsConvexMeasureExistsPred2 v := by
  obtain ⟨s, h1, h2⟩ := Q.node (Q.D.ul v)
  refine ⟨s, ?_, ?_⟩
  · rw [AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.artin_galois_eq_lem_8842, h1]
    rfl
  · rw [AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.artin_galois_eq_lem_8842, h2]
    show _ = ((p.1.ι (Q.E.MatrixLinearNs2022.τ • Q.E.ul v) : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P))
    rw [Q.val_fld_4746]

theorem artin_galois_eq_lem_942 : Q.artinGaloisDef_196.ConvexMeasureNs310 ∧ Q.IsArtinGaloisExistsPred100.ConvexMeasureNs310 := by
  exact ⟨AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.convex_measure_eq_lem_2858 _ Q.D.convex_measure_eq_lem_2858, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.convex_measure_eq_lem_2858 _ Q.E.convex_measure_eq_lem_2858⟩

theorem core_arithmetic_ne_zero_lem_58 : Q.artinGaloisDef_196.matrix_linear_le_lem_12 = ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.polynomialRingsDef_44.matrix_linear_le_lem_12 ∧ Q.IsArtinGaloisExistsPred100.matrix_linear_le_lem_12 = ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.polynomialRingsDef_44.matrix_linear_le_lem_12 := by
  exact ⟨AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.finrank_lt_lem_72 _ Q.D.convex_measure_eq_lem_2858, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.finrank_lt_lem_72 _ Q.E.convex_measure_eq_lem_2858⟩

theorem artin_galois_eq_lem_8462 (y : S.R.F) : norm_integral_eq_of_measurable_lem Q.artinGaloisDef_196 = norm_integral_eq_of_measurable_lem Q.D.polynomialRingsDef_44 ∧ norm_integral_eq_of_measurable_lem Q.IsArtinGaloisExistsPred100 = norm_integral_eq_of_measurable_lem Q.E.polynomialRingsDef_44 ∧
    tensorLiouvilleDef_126 Q.artinGaloisDef_196 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 p.1.P) y) = tensorLiouvilleDef_126 Q.D.polynomialRingsDef_44 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 p.1.P) y) ∧
    tensorLiouvilleDef_126 Q.IsArtinGaloisExistsPred100 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 p.1.P) y) = tensorLiouvilleDef_126 Q.E.polynomialRingsDef_44 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 p.1.P) y) := by
  exact ⟨AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.witt_subspace_eq_of_matrix_zmod_lem _ _, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.witt_subspace_eq_of_matrix_zmod_lem _ _,
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.matrix_linear_eq_lem_6834 _ _ _, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.matrix_linear_eq_lem_6834 _ _ _⟩

theorem matrix_linear_eq_lem_13182 (s : OnePoint (PrimeZmodPrimeStruct p.1.P)) (z : S.R.F) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s (((((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0)) • z) Q.artinGaloisDef_196 =
        ((p.1.P : ℕ) : ℝ) ^ Q.b * ConvexMeasureNs1422.convex_measure_le_lem_46 ((primePrimeDef_4 p.1.P).up Q.b s) z Q.D.polynomialRingsDef_44 ∧
      ConvexMeasureNs1422.convex_measure_le_lem_46 s (((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) • z) Q.IsArtinGaloisExistsPred100 =
        ((p.1.P : ℕ) : ℝ) ^ Q.b' * ConvexMeasureNs1422.convex_measure_le_lem_46 ((primePrimeDef_4 p.1.P).up Q.b' s) z Q.E.polynomialRingsDef_44 := by
  have hP : ∀ j : ℕ, (((p.1.P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := fun j => by
    have := p.1.P.2.pos
    positivity
  constructor
  · unfold artinGaloisDef_196
    rw [AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.convex_measure_eq_lem_6368, div_self (hP _), one_smul]
  · unfold IsArtinGaloisExistsPred100
    rw [AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.convex_measure_eq_lem_6368, div_self (hP _), one_smul]

end ArtinGaloisNs2042

end ArtinDedekindLSeries.ArtinGaloisNs66
