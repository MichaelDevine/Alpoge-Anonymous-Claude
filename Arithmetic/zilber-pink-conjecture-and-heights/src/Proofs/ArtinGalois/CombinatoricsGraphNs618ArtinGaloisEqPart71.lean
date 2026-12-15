module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart13
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart16
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart10
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L}

theorem artin_galois_eq_zero_lem_1008 (p : CoreArithmeticNs226 L) {u x : h.W.M.F} (hu : CoreArithmeticNs3832 h u) (hx : CoreArithmeticNs3832 h x) :
    defect (h.norm_iff_lem p) u x = 0 := by
  have hu0 := hu.convex_measure_eq_zero_lem_854
  have hx0 := hx.convex_measure_eq_zero_lem_854
  have hiso := hu.prime_spectrum_ideal_norm_ideal_le_lem_2 (artin_galois_eq_lem_4758 h) p hx
  have hb := ((h.norm_iff_lem p).convex_measure_eq_zero_lem_526 u x).2 ((h.norm_iff_lem p).nu_2 x) ((h.norm_iff_lem p).abs_eq_zero_lem_218 x x).2.1
  rw [(h.norm_iff_lem p).abs_eq_zero_lem_38, core_arithmetic_eq_zero_lem_808 hu0, core_arithmetic_eq_zero_lem_808 hx0, dist_comm, hiso, CoreArithmeticNs3666.abs_le_lem_16] at hb
  have hnn := prime_le_lem_114 (h.norm_iff_lem p) hu0 hx0
  unfold defect at hnn ⊢
  linarith

theorem artin_galois_le_lem_258 (p : CoreArithmeticNs226 L) {x x' T T' Λ : h.W.M.F} (hx : CoreArithmeticNs3832 h x) (hx' : CoreArithmeticNs3832 h x')
    (hT : CoreArithmeticNs3832 h T) (hT' : CoreArithmeticNs3832 h T') (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs T T') (he : x ⊞₂ T = x' ⊞₂ T)
    (hkx : FilteredRingGrading.WittSubspacePointsNs4 T T' x') (h_step_hyp_28702 : FilteredRingGrading.WittSubspacePointsNs4 T T' Λ) (hΛ : Λ.integrable_integral_eq_of_tendsto_lem = 0) :
    (h.norm_iff_lem p).b Λ ((h.norm_iff_lem p).nu_2 x) ≤ (h.norm_iff_lem p).b Λ ((h.norm_iff_lem p).nu_2 x') := by
  have hx0 := hx.convex_measure_eq_zero_lem_854
  have h_log_height_le_hyp_4 := hx'.convex_measure_eq_zero_lem_854
  have val_fld_2864 := hT.convex_measure_eq_zero_lem_854
  have h_step_hyp_24714 := hT'.convex_measure_eq_zero_lem_854
  have hd := artin_galois_eq_zero_lem_1008 p hT hx
  have h1 := core_arithmetic_le_lem_4506 (h.norm_iff_lem p) hΛ hx0 val_fld_2864
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero, he] at h1
  have hk : FilteredRingGrading.WittSubspacePointsNs4 T T' (x' ⊞₂ T) := h_eq_hyp_3362.convex_measure_eq_lem_6714 hkx h_eq_hyp_3362.convex_measure_eq_lem_3640
  have hip : tensorLiouvilleDef_126 (x' ⊞₂ T) T' + tensorLiouvilleDef_126 (x' ⊞₂ T) T = 0 := by
    have := (h_eq_hyp_3362.polynomial_rings_iff_lem_330 (x' ⊞₂ T)).1 hk
    linarith
  have hm : (x' ⊞₂ T).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_log_height_le_hyp_4, val_fld_2864, add_zero]
  have hsum : T' ⊞₂ T = 0 := h_eq_hyp_3362.symm
  have h2 := core_arithmetic_le_lem_2494 (h.norm_iff_lem p) hm h_step_hyp_24714 val_fld_2864 hΛ hsum (hT'.core_arithmetic_eq_of_prime_lem_50 (artin_galois_eq_lem_4758 h) p hT) hip
  rw [h_eq_hyp_3362.convex_measure_eq_lem_4070 hkx] at h2
  have h_eq_hyp_4498 := (h_eq_hyp_3362.polynomial_rings_iff_lem_330 Λ).1 h_step_hyp_28702
  linarith

end AnalyticZeroFree.Field.Quantitative
