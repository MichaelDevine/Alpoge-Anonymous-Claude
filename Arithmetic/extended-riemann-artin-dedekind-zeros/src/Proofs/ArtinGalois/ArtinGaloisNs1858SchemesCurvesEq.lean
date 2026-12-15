module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1858

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem schemes_curves_eq_lem_2 (E : SchemesCurvesNs564 L) {m q : ℕ} [NeZero q] {a Θ : ConvexMeasureNs884 L} (ha : E.ArtinGaloisNs1154 m a q) (hΘ : E.ArtinGaloisNs1154 m Θ q)
    (ξ : ℝ≥0) {X X' : towerBound → convexMeasureDef_696 E.w.D q} (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X') :
    E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q X') (E.S.nu_2 (ξ • E.ℛ.matrix_linear_exists_lem_470 Θ q X')) =
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.S.nu_2 (ξ • E.ℛ.matrix_linear_exists_lem_470 Θ q X)) := by
  obtain ⟨g, hg⟩ := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.conj hX hX'
  subst hg
  have core_arithmetic_prop_of_prime_lem_8 : ∀ {b : ConvexMeasureNs884 L}, E.ArtinGaloisNs1154 m b q → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m b := fun h =>
    ⟨h.1, h.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h.2.2.2.1⟩
  have h1 : E.ℛ.matrix_linear_exists_lem_470 a q (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_1760 g X) = g • E.ℛ.matrix_linear_exists_lem_470 a q X :=
    ((E.ℛ.eqv (core_arithmetic_prop_of_prime_lem_8 ha) ha.2.2.2.2) g X hX).symm
  have h2 : E.ℛ.matrix_linear_exists_lem_470 Θ q (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_1760 g X) = g • E.ℛ.matrix_linear_exists_lem_470 Θ q X :=
    ((E.ℛ.eqv (core_arithmetic_prop_of_prime_lem_8 hΘ) hΘ.2.2.2.2) g X hX).symm
  rw [h1, h2, ← PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_360, ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_2948 E.S, ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_3396 E.S]

end ArtinDedekindLSeries.ArtinGaloisNs1858

end
