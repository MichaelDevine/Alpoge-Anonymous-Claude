module
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem core_arithmetic_prop_lem_3264 {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ em : ℝ}
    (I : CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ em) {D' R' o' ν' U' δ' h_step_hyp_37284 Λ' em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ h_step_hyp_37284)
    (hΛ : Λ ≤ Λ') (he : em ≤ em') :
    ∃ I' : CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D' R' o' ν' lo U' δ' h_step_hyp_37284 S Λ' em', I'.y = I.y := by
  refine
    ⟨{ prop_fld_1368 := I.prop_fld_1368
       prop_fld_376 := I.prop_fld_376
       prop_fld_1660 := I.prop_fld_1660
       prop_fld_1416 := I.prop_fld_1416
       y := I.y
       rat := PolynomialRingsNs52.witt_subspace_prop_lem_1006 I.rat hR hD ho
       abs_le_lem_2132 := I.abs_le_lem_2132.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := PolynomialRingsNs52.convex_measure_prop_lem_278 I.mod hΛ he
       val_fld_4388 := I.val_fld_4388 }, rfl⟩
  intro Q _ hQ diff_on_diff_exists_lem_8 J
  exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (I.abv Q hQ (fun α => ⟨(diff_on_diff_exists_lem_8 α).1, (diff_on_diff_exists_lem_8 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800
