module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CombinatoricsGraphNs678MatrixLinearNs104
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.CoreArithmeticNs1030ConvexMeasureLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1030

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem core_arithmetic_eq_lem_20344 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (θ : ℝ≥0) : (coreArithmeticDef_464 P θ).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨hanti, hle, witt_subspace_eq_zero_lem_174, hsupp⟩ := hP
  refine ⟨fun k i j hij => min_le_min_right _ (hanti k hij), fun j k => (min_le_left _ _).trans (hle j k),
    fun j k hj => by simp [coreArithmeticDef_464, witt_subspace_eq_zero_lem_174 j k hj], fun j k coeff_ne_zero_of_val_lem => hsupp j k ?_⟩
  intro h0
  apply coeff_ne_zero_of_val_lem
  simp [coreArithmeticDef_464, h0]

theorem core_arithmetic_eq_lem_9228 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (θ : ℝ≥0) : (coreArithmeticDef_1882 P θ).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨hanti, hle, witt_subspace_eq_zero_lem_174, hsupp⟩ := hP
  refine ⟨fun k i j hij => tsub_le_tsub_right (hanti k hij) _, fun j k => tsub_le_self.trans (hle j k),
    fun j k hj => by simp [coreArithmeticDef_1882, witt_subspace_eq_zero_lem_174 j k hj], fun j k coeff_ne_zero_of_val_lem => hsupp j k ?_⟩
  intro h0
  apply coeff_ne_zero_of_val_lem
  simp [coreArithmeticDef_1882, h0]

theorem core_arithmetic_eq_lem_17082 (P : AbelianHeightsNs136) (θ : ℝ≥0) (h η : ℝ) :
    (coreArithmeticDef_464 P θ).convex_measure_eq_lem_2594 h η = fun j μ => min (P.convex_measure_eq_lem_2594 h η j μ) θ := by
  funext j μ
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 coreArithmeticDef_464
  split_ifs <;> simp

theorem core_arithmetic_eq_lem_14854 (P : AbelianHeightsNs136) (θ : ℝ≥0) (h η : ℝ) :
    (coreArithmeticDef_1882 P θ).convex_measure_eq_lem_2594 h η = fun j μ => P.convex_measure_eq_lem_2594 h η j μ - θ := by
  funext j μ
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 coreArithmeticDef_1882
  split_ifs <;> simp

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1030
