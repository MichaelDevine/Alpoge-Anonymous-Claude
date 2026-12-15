module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.CoreArithmetic.BaseLogIff2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

open Classical

theorem log_eq_of_exp_lem (g : CoreArithmeticNs2422) (h η ε₁ : ℝ) (r κ : ℕ) (hr : 1 ≤ r) (hη : g.η = η) (hε : 0 < ε₁)
    (prop_fld_734 : ε₁ ≤ 1 / 10) (hβ : g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h) (k : Fin κ) (l : Fin (r + 1)) :
    (IsLogLePred52 r η ⌊Real.log ε₁ / η⌋ l).convex_measure_eq_lem_2594 h η =
      IsSumLePred86 g ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊ ((k, l) : MatrixLinearNs1586 κ r) := by
  have h_lt_hyp_1032 : 0 < η := hη ▸ g.val_fld_6058
  have h_le_hyp_6070 : η ≤ 1 / 50 := hη ▸ g.prop_fld_1322
  have hh : 0 < h := hβ ▸ mul_pos g.val_fld_5168 (Real.exp_pos _)
  have hpos : 0 ≤ Real.log ε₁⁻¹ / η :=
    div_nonneg (Real.log_nonneg ((one_le_inv₀ hε).mpr (by linarith))) h_lt_hyp_1032.le
  have hfl : ⌊Real.log ε₁ / η⌋ = -((⌈Real.log ε₁⁻¹ / η⌉₊ : ℕ) : ℤ) := by
    have diff_on_diff_exists_lem_8 : Real.log ε₁ / η = -(Real.log ε₁⁻¹ / η) := by rw [Real.log_inv]; ring
    rw [diff_on_diff_exists_lem_8, Int.floor_neg, Int.natCast_ceil_eq_ceil hpos]
  have hce : ⌈Real.log 2 / η⌉ = ((⌈Real.log 2 / η⌉₊ : ℕ) : ℤ) :=
    (Int.natCast_ceil_eq_ceil (div_nonneg (Real.log_nonneg (by norm_num)) h_lt_hyp_1032.le)).symm
  generalize artin_galois_exists_lem_838 : ⌈Real.log ε₁⁻¹ / η⌉₊ = kl at hβ hfl ⊢
  generalize h_ne_hyp_194 : ⌈Real.log 2 / η⌉₊ = val_fld_1420 at hce ⊢
  have hβ' : g.β = h * Real.exp (-((kl : ℝ) * η)) := by
    rw [← hβ, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hnt : IsSumLePred86 g kl kl val_fld_1420 ((k, l) : MatrixLinearNs1586 κ r) =
      IsSumLePred86 (Base.coreArithmeticDef_1666 h η hh h_lt_hyp_1032 h_le_hyp_6070 kl val_fld_1420) kl kl val_fld_1420 ((k, l) : MatrixLinearNs1586 κ r) := by
    unfold IsSumLePred86 CoreArithmeticNs2422.absDef_114
    rw [hβ', hη]
    rfl
  rw [hnt, Base.core_arithmetic_eq_lem_12550 hh h_lt_hyp_1032 h_le_hyp_6070 kl val_fld_1420]
  congr 1
  funext j k'
  simp only [IsLogLePred52, Base.IsCoreArithmeticLePred66, hfl, hce, Nat.sub_sub]

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838
