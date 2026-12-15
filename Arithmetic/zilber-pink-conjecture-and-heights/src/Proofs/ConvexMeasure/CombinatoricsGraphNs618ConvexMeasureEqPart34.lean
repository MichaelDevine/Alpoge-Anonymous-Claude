module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart80
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1972Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCutIntegrableEq96
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

theorem convex_measure_eq_of_matrix_lem_24 {R : Type} [CommRing R] {M : ConvexMeasureNs826.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    ConvexMeasureNs826.matrixLinearDef_900 (A ⊓ B.tensorLiouvilleDef_10 t) = ConvexMeasureNs826.matrixLinearDef_900 A - ConvexMeasureNs826.matrixLinearDef_900 (A.map t) + ConvexMeasureNs826.matrixLinearDef_900 (A.map t ⊓ B) := by
  have h1 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t (A ⊓ B.tensorLiouvilleDef_10 t)
  have h2 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t A
  rw [CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14] at h1
  have h3 : A ⊓ B.tensorLiouvilleDef_10 t ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ = A ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (CoreArithmeticNs170.Sub.matrix_le_lem_8 t bot_le)]
  rw [h3] at h1
  linarith

theorem convex_measure_eq_lem_6146 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) (p : K × K) :
    (ConvexMeasureNs166.convexMeasureDef_604 𝔟 h).convex_measure_eq_lem_120 p = FilteredRingGrading.propIndicator (𝔟.convex_measure_eq_lem_120 p) := by
  apply FilteredRingGrading.ext
  funext a
  simp only [CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106, FilteredRingGrading.convex_measure_le_lem_1502, ConvexMeasureNs166.convexMeasureDef_604]
  split_ifs <;> simp [MatrixLinearNs1896.convex_measure_eq_lem_1444]

theorem convex_measure_le_of_matrix_det_lem_10 {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) :
    𝔟.matrixDef_630 g z R ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convex_measure_eq_lem_120 (-g 0 1, g 0 0))) z := by
  have hb := (matrix_linear_le_lem_220 hg (ConvexMeasureNs166.convexMeasureDef_604 𝔟 h) z R hz).2
  rw [convex_measure_eq_lem_6146, convex_measure_eq_lem_500] at hb
  have hc : (ConvexMeasureNs166.convexMeasureDef_604 𝔟 h).matrixDef_630 g z R = 𝔟.matrixDef_630 g z R := by
    unfold CoreArithmeticNs2430.matrixDef_630
    have hae : (fun a : ℝ => ((ConvexMeasureNs166.convexMeasureDef_604 𝔟 h).step a).matrixDef_630 g z R - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0)
        =ᵐ[MeasureTheory.volume] (Set.Ioc (0 : ℝ) 1).indicator fun _ => 𝔟.matrixDef_630 g z R := by
      have h0 : ∀ᵐ a : ℝ ∂MeasureTheory.volume, a ≠ 0 :=
        MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton 0)
      filter_upwards [h0] with a ha
      simp only [ConvexMeasureNs166.convexMeasureDef_604, Set.indicator, Set.mem_Ioc]
      rcases lt_or_gt_of_ne ha with ha | ha
      · simp only [ha.le, ha, if_true, not_lt.2 ha.le, false_and, if_false]
        rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hz, FilteredRingGrading.convex_measure_eq_lem_2104]; ring
      · by_cases h1 : a ≤ 1
        · simp [not_le.2 ha, not_lt.2 ha.le, h1, ha]
        · simp only [not_le.2 ha, not_lt.2 ha.le, h1, if_false, and_false, sub_zero]
          rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hz, ConvexMeasureNs2080.convex_measure_eq_zero_lem_618]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
    simp
  linarith [hc ▸ hb]

def matrixDef_906 (u : ℤ) (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * matrixDef_736 !![(1 : ℤ), u; 0, 1] e

theorem convex_measure_eq_lem_4320 {K : Type} [Field K] (c : K) (q e : ℕ) :
    matrixMatrixDef_86 !![1, -c; 0, 1] q e = trunc K q e * matrixDef_736 !![1, c; 0, 1] e := by
  unfold matrixMatrixDef_86
  congr 1
  apply Matrix.inv_eq_right_inv
  rw [← polynomial_rings_eq_of_matrix_lem_104]
  have : (!![1, c; 0, 1] * !![1, -c; 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [this, matrix_det_coeff_ne_zero_lem]

theorem convex_measure_eq_lem_1284 {K : Type} [Field K] (u : ℤ) (q e : ℕ) :
    matrixMatrixDef_262 K (matrixDef_906 u q e) = trunc K q e * matrixDef_736 !![1, (u : K); 0, 1] e := by
  unfold matrixDef_906 matrixMatrixDef_262
  rw [show (Int.cast : ℤ → K) = ⇑(Int.castRingHom K) from rfl, Matrix.map_mul, polynomial_rings_eq_of_matrix_lem_174]
  congr 1
  · ext i j; simp [trunc]
  · congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem prime_zmod_eq_lem_18 (u : ℤ) (q e : ℕ) : matrixMatrixDef_86 (convexMeasureDef_306 u) q e = matrixMatrixDef_262 ℚ (matrixDef_906 u q e) := by
  rw [convex_measure_eq_lem_1284, convexMeasureDef_306, convex_measure_eq_lem_4320]

theorem zmod_eq_of_prime_lem_22 (P : Nat.Primes) (u : ℤ) (q e : ℕ) :
    matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P (u : ZMod P))) q e = matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (matrixDef_906 u q e) := by
  have hk : convexMeasureDef_372 P (u : ZMod P) = (u : PrimeZmodPrimeStruct P) := by
    unfold convexMeasureDef_372
    rw [ZMod.natCast_val, ZMod.cast_intCast (dvd_refl _)]
  rw [convex_measure_eq_lem_1284, ← hk, zmodZmodDef_76, matrixDef_26, OnePoint.elim_some, convex_measure_eq_lem_4320]

theorem matrix_det_ne_zero_of_prime_zmod_lem (P : Nat.Primes) (v : ZMod P) : matrixMatrixDef_62 (matrixDef_26 (zmodZmodDef_76 P v)) = (convexMeasureDef_372 P v, 1) := by
  simp [matrixMatrixDef_62, zmodZmodDef_76, matrixDef_26]

theorem convex_measure_le_of_matrix_det_lem_16 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (matrixMatrixDef_86 g q e) ≤ 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q := by
  have hF : IsUnit (matrixDef_736 g e).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_50 hg e)
  have h1 : (matrixDef_736 g e)⁻¹ * matrixDef_736 g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : matrixDef_736 g e * (matrixDef_736 g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold matrixMatrixDef_86
  rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).tensorLiouvilleDef_10 (matrixDef_736 g e)).map (trunc K q e)) e

end AnalyticZeroFree
