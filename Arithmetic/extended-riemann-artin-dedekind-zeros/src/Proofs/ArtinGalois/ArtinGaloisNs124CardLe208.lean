module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs2780ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs124
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_208 (E : SchemesCurvesNs564 L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.CoreArithmeticNs2718 ≤ E.Z ^ 2 := by
  have hD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    rw [ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2780.galois_finrank_card_ne_zero_lem E.w]
    have h5 := E.core_arithmetic_le_lem_6742
    have h1 : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) < ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast h1
    linarith [E.pow_le]
  have hK : (E.CoreArithmeticNs2718 : ℝ) ≤ E.Z := by
    have h2 := E.prop_fld_1156
    have : E.CoreArithmeticNs2718 ≤ E.g.K := by
      rw [E.matrix_linear_eq_lem_10742]
      exact Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (by exact_mod_cast this) E.core_arithmetic_ne_lem_180
  have h_diff_hyp : 0 ≤ E.Z := by linarith [E.prop_fld_1142]
  calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.CoreArithmeticNs2718 ≤ E.Z * E.Z := mul_le_mul hD hK (Nat.cast_nonneg _) h_diff_hyp
    _ = E.Z ^ 2 := by ring

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs124

end

