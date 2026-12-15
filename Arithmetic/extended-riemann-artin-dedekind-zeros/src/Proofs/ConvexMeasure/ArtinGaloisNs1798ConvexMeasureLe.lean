module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs1798

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

theorem convex_measure_le_lem_3170 {𝔏 : Type*} [CoreArithmeticExtendNs4 𝔏] {x y : FilteredRingGrading 𝔏} {ρ c : ℝ} (hρ : 0 ≤ ρ)
    (hx : ConvexMeasureExactNs x ρ) (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hc : ∀ a, tensorLiouvilleDef_126 y (FilteredRingGrading.propIndicator (x.step a)).matrix_linear_eq_lem_3254 ≤ c) :
    tensorLiouvilleDef_126 y x ≤ 2 * ρ * c := by
  have matrix_linear_exists_lem_288 : ∀ a, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.step a)) y ≤ c := by
    intro a
    have h1 := hc a
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_5708, hy, mul_zero, add_zero] at h1
    rwa [convex_measure_eq_lem_500]
  rw [convex_measure_eq_lem_500, FilteredRingGrading.integral_eq_lem_346 hρ hx.1 hx.2 y, hy, mul_zero, zero_add]
  have hle : (-ρ) ≤ ρ := by linarith
  calc ∫ a in -ρ..ρ, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.step a)) y ≤ ∫ _a in -ρ..ρ, c :=
        intervalIntegral.integral_mono_on hle (FilteredRingGrading.integrable_eq_lem_222 x y (-ρ) ρ)
          intervalIntegrable_const fun a _ => matrix_linear_exists_lem_288 a
    _ = 2 * ρ * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

end ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs1798
