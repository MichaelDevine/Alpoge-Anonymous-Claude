module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumLog
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticLe
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisEqPart4
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisEqPart6
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesIntegrableExpEq
public import Proofs.ArtinGalois.ArtinDedekindLSeriesSumLe360
public import Proofs.CoreArithmetic.CoreArithmeticNs1296CoreArithmeticLe
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCombinatoricsGraphIff
public import Proofs.ArtinGalois.ArtinGaloisNs2342SqrtLe8
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois1946
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois828
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois14

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1258

set_option maxHeartbeats 800000 in
theorem artin_galois_prop_of_log_lem_8 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}
    (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) (h_le_hyp_5986 : 1 ≤ h_le_hyp_6298)
    (hx : (99 + 18 * Real.log Q) ^ 2 ≤ ArtinGaloisNs846.x)
    (hμ : (ConvexMeasureIncNs.disjoint_le_lem_4 (L := L)).choose * ArtinGaloisNs846.w.artinGaloisDef_1328 * R.Z ^ 20 * Real.log (R.Z ^ 20 *
        (1 + matrixLinearDef_20 R.prop_fld_288 R.supp + ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ 5 * Real.sqrt ArtinGaloisNs846.I) /
          (ArtinGaloisNs846.x * (1 + matrixLinearDef_20 R.prop_fld_288 R.supp))⁻¹) ^ 2 + 10 ≤ ArtinGaloisNs846.h)
    (h_eq_hyp_4822 : ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ArtinGaloisNs846.card_le_lem_296 p ≤ ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ 2)
    (h_step_hyp_52394 : ∑ p ∈ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p = Real.log Q)
    (hem : ∑ ν : Fin ArtinGaloisNs846.N, sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (R.S (.inl ν)) = ∑ b, sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (ArtinGaloisNs846.CoreArithmeticNs2796 b))
    (v : R.supp → Fin ArtinGaloisNs846.I → SchemesCurvesNs564.ConvexMeasureNs1294 L)
    (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q')
    (matrix_linear_mem_lem_2216 : ∀ p ∈ R.card_le_of_mvpoly_poly_lem_20,
      ∑ b, (((R.L' p).A : ℝ) * sumDef_566 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) + (R.L' p).CoreArithmeticNs30 (R.sumDef_126 p.1 p.2 b)) -
          (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) ≤
        (R.prop_fld_288 p.1).b (R.IsZmodZmodExistsPred8 X) ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)))
    (hgq : ∀ p ∈ R.artinGaloisDef_78,
      ∑ ν : Fin ArtinGaloisNs846.N, (R.r' * ArtinGaloisNs846.a₀ * sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (R.S (.inl ν)) -
          ArtinGaloisNs846.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
          ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) ≤
        (R.prop_fld_288 p.1).b (R.IsZmodZmodExistsPred8 X) ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)))
    (hcc : ∀ p ∈ R.card_le_of_mvpoly_poly_lem_20,
      (R.prop_fld_288 p.1).b (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) ≤
          ∑ b, ((R.L' p).A : ℝ) * sumDef_566 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) + ArtinGaloisNs846.card_le_lem_296 p.1 * R.logCardDef +
            (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) ∧
        ArtinGaloisNs846.card_le_lem_296 p.1 * R.logCardDef - (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) ≤
          (R.prop_fld_288 p.1).b (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)))
    (h_le_hyp_2628 : ∀ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.matrix_linear_mem_lem_514 * R.logCardDef - ArtinGaloisNs846.matrix_linear_mem_lem_514 * ArtinGaloisNs846.x ^ (-8 : ℝ) ≤
      (R.prop_fld_288 p.1).b (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)))
    (h_step_hyp_22042 : tensorLiouvilleDef_126 (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) (R.MatrixLinearNs1124 X artinGaloisDef_1172) ≤ R.logCardDef + ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ (-9 : ℝ))
    (hm1 : (R.IsZmodZmodExistsPred8 X).integrable_integral_eq_of_tendsto_lem = 0) (matrix_linear_eq_zero_lem_508 : (R.CoreArithmeticNs1604 X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0) (prop_fld_212 : (R.MatrixLinearNs1124 X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0)
    (h_le_hyp_3382 : ∀ p : R.supp, (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0)
    (hn1 : norm_integral_eq_of_measurable_lem (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) ^ 2 ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4)
    (h_mem_hyp_2430 : ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) +
        ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172) ≤ ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ 5 * Real.sqrt ArtinGaloisNs846.I)
    (yp mvpolyPolyDef_1426 y2 : ArtinGaloisNs846.w.W.M.F)
    (hyp : ArtinGaloisNs846.w.IsRat yp (R.Z ^ 20) (ArtinGaloisNs846.D + ArtinGaloisNs846.I * ArtinGaloisNs846.h))
    (h_step_hyp_2118 : norm_integral_eq_of_measurable_lem (absDef_564 yp) ≤ (ArtinGaloisNs846.x * (1 + matrixLinearDef_20 R.prop_fld_288 R.supp))⁻¹)
    (h_step_hyp_20634 : dist yp (R.IsZmodZmodExistsPred8 X) ≤ ArtinGaloisNs846.x ^ (-11 : ℝ) * Real.sqrt (ArtinGaloisNs846.x * ArtinGaloisNs846.I) * Real.log ArtinGaloisNs846.x)
    (hyA : ArtinGaloisNs846.w.IsRat mvpolyPolyDef_1426 (R.Z ^ 20) (ArtinGaloisNs846.h / ArtinGaloisNs846.x))
    (h_step_hyp_13864 : norm_integral_eq_of_measurable_lem (absDef_564 mvpolyPolyDef_1426) ≤ (ArtinGaloisNs846.x * (1 + matrixLinearDef_20 R.prop_fld_288 R.supp))⁻¹)
    (h_step_hyp_28736 : dist mvpolyPolyDef_1426 (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ≤ (R.sc'.T)⁻¹)
    (hy2 : ArtinGaloisNs846.w.IsRat y2 (R.Z ^ 20) (ArtinGaloisNs846.h / ArtinGaloisNs846.x))
    (h_le_hyp_5294 : norm_integral_eq_of_measurable_lem (absDef_564 y2) ≤ (ArtinGaloisNs846.x * (1 + matrixLinearDef_20 R.prop_fld_288 R.supp))⁻¹)
    (h_step_hyp_8608 : dist y2 ((ArtinGaloisNs846.x ^ 10).toNNReal • R.MatrixLinearNs1124 X artinGaloisDef_1172) ≤ (R.sc'.T)⁻¹) :
    ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * ∑ b, (R.L' p).CoreArithmeticNs30 (R.sumDef_126 p.1 p.2 b) ≤
      ArtinGaloisNs846.D - R.r' * Real.log Q * ArtinGaloisNs846.a₀ * ∑ b, sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (ArtinGaloisNs846.CoreArithmeticNs2796 b) +
        Real.log Q / 2 * ArtinGaloisNs846.a₀ * (∑ ν : Fin ArtinGaloisNs846.N, ∑ τ,
          ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
        ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ / (3 * Real.sqrt ArtinGaloisNs846.x) := by
  classical
  obtain ⟨-, prod_prop_lem⟩ := (ConvexMeasureIncNs.disjoint_le_lem_4 (L := L)).choose_spec
  have h_le_hyp_8546 : (5 : ℝ) ≤ Q := by exact_mod_cast R.prop_fld_470
  have h_le_hyp_7830 : 0 < Real.log Q := Real.log_pos (by linarith)
  have hx1 : 1 ≤ ArtinGaloisNs846.x := le_trans (by nlinarith) hx
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hI : (1 : ℝ) ≤ ArtinGaloisNs846.I := by exact_mod_cast R.I_pos
  have val_fld_588 : 1 ≤ R.Z := le_trans (by norm_num) R.prop_fld_1142
  have hh : 1 ≤ ArtinGaloisNs846.h := le_trans (one_le_pow₀ val_fld_588) R.prop_fld_1728
  have ha₀ : ArtinGaloisNs846.a₀ = ArtinGaloisNs846.h * ArtinGaloisNs846.x := rfl
  have hwt : ∀ p : CoreArithmeticNs226 L, 0 ≤ ArtinGaloisNs846.w.galoisLogCardDef p := fun p =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hΘ : 0 ≤ matrixLinearDef_20 R.prop_fld_288 R.supp :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (R.prop_fld_288 p).artin_galois_le_lem_98
  have hT : ArtinGaloisNs846.x ^ 6 ≤ R.sc'.T := by
    have coeff_ne_zero_of_val_lem : R.artinGaloisDef_1540.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he, Finset.sum_empty] at h_step_hyp_52394
      linarith
    obtain ⟨p, hp⟩ := coeff_ne_zero_of_val_lem
    have h_step_hyp_7150 := (R.prop_fld_1178 p (Finset.mem_filter.1 hp).1).2.1
    have h_step_hyp_59316 : ArtinGaloisNs846.x ^ 6 ≤ R.Z := by
      have h1 : ArtinGaloisNs846.x ^ (6 : ℝ) ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.prop_fld_306])
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        one_le_pow₀ (by exact_mod_cast R.prime_fld_4.one_lt.le)
      have h4 : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
      nlinarith [R.card_le_fld_14]
    calc ArtinGaloisNs846.x ^ 6 ≤ R.Z := h_step_hyp_59316
      _ = R.Z ^ 1 := (pow_one _).symm
      _ ≤ R.Z ^ h_le_hyp_6298 := pow_le_pow_right₀ val_fld_588 h_le_hyp_5986
      _ ≤ R.sc'.T := h_step_hyp_7150
  have h_lt_hyp_2140 : 0 ≤ ArtinGaloisNs846.a₀ := by rw [ha₀]; exact mul_nonneg (by linarith) hx0.le
  have h0 : (0 : ℝ) ≤ ArtinGaloisNs846.h := by linarith
  have h_le_hyp_8776 : 0 ≤ (ArtinGaloisNs846.I : ℝ) * ArtinGaloisNs846.h := mul_nonneg (by linarith) h0
  set Θ := matrixLinearDef_20 R.prop_fld_288 R.supp with h_step_hyp_4054
  set W := ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ 5 * Real.sqrt ArtinGaloisNs846.I with h_eq_hyp_5796
  set δ₀ := (ArtinGaloisNs846.x * (1 + Θ))⁻¹ with h_step_hyp_59250
  have h_le_hyp_10286 : 0 < 1 + Θ := by linarith
  have prop_fld_1244 : 0 < δ₀ := inv_pos.2 (mul_pos hx0 h_le_hyp_10286)
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := mul_nonneg (mul_nonneg h_lt_hyp_2140 (pow_nonneg hx0.le 5)) (Real.sqrt_nonneg _)
  have hU := R.disjoint_abs_lt_lem
  have hD := R.disjoint_eq_lem_16
  have h_le_hyp_11350 : matrixLinearDef_20 R.prop_fld_288 (R.combinatorics_graph_prop_lem_72 ∪ R.artinGaloisDef_1540) = Θ := by rw [hU]
  have h_le_hyp_11598 : 20 * δ₀ * (1 + matrixLinearDef_20 R.prop_fld_288 (R.combinatorics_graph_prop_lem_72 ∪ R.artinGaloisDef_1540)) ≤ 1 := by
    have e : δ₀ * (1 + Θ) = ArtinGaloisNs846.x⁻¹ := by
      rw [h_step_hyp_59250, mul_inv, mul_assoc, inv_mul_cancel₀ h_le_hyp_10286.ne', mul_one]
    rw [h_le_hyp_11350, mul_assoc, e, ← div_eq_mul_inv, div_le_one hx0]
    nlinarith
  have h_step_hyp_36160 : R.artinGaloisDef_656 X artinGaloisDef_1172 = ArtinGaloisNs846.matrix_linear_mem_lem_514.toNNReal • R.MatrixLinearNs1124 X artinGaloisDef_1172 := rfl
  have h_eq_zero_hyp_104 : (R.artinGaloisDef_656 X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0 := by rw [h_step_hyp_36160, PlacedTensorLiouville.FilteredRingGrading.integral_le_lem_12, prop_fld_212, mul_zero]
  have h_mem_hyp_1604 : ∀ p ∈ R.card_le_of_mvpoly_poly_lem_20, dist ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) Chain2.o =
      norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) := by
    intro p _
    have h0 := (R.prop_fld_288 p.1).norm_iff_lem.abs_eq_zero_lem_38 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)
    rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 (h_le_hyp_3382 p)] at h0
    exact h0
  have h_step_hyp_3190 : ∀ p : CoreArithmeticNs226 L, dist ((R.prop_fld_288 p).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) Chain2.o = norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172) := by
    intro p
    have h0 := (R.prop_fld_288 p).norm_iff_lem.abs_eq_zero_lem_38 (R.artinGaloisDef_656 X artinGaloisDef_1172)
    rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_eq_zero_hyp_104] at h0
    exact h0
  have h_step_hyp_33326 : ∑ p ∈ R.combinatorics_graph_prop_lem_72 ∪ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p * dist ((R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p) Chain2.o ≤ W := by
    have e1 : ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * dist ((R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p.1) Chain2.o =
        ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * dist ((R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p) Chain2.o :=
      R.sum_eq_lem_1050 (fun p => ArtinGaloisNs846.w.galoisLogCardDef p * dist ((R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p) Chain2.o)
    have e2 : ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 * dist ((R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p.1) Chain2.o =
        ∑ p ∈ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p * dist ((R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p) Chain2.o :=
      R.sum_lt_lem_152 (fun p => ArtinGaloisNs846.w.galoisLogCardDef p * dist ((R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p) Chain2.o)
    have matrix_linear_eq_lem_9940 : ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * dist ((R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p.1) Chain2.o =
        ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p.1 = (R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) from
          R.artin_galois_eq_lem_5884 v X artinGaloisDef_1172 p (R.artin_galois_lt_lem_646 hp), h_mem_hyp_1604 p hp]
    have matrix_linear_eq_lem_662 : ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 * dist ((R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p.1) Chain2.o =
        ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p.1 = (R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172) from
          R.artin_galois_eq_lem_3294 v X artinGaloisDef_1172 p (R.artin_galois_eq_lem_4388 hp), h_step_hyp_3190 p.1]
    calc ∑ p ∈ R.combinatorics_graph_prop_lem_72 ∪ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p * dist ((R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p) Chain2.o
        = ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * dist ((R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p) Chain2.o +
          ∑ p ∈ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p * dist ((R.artinGaloisDef_1088 v X artinGaloisDef_1172).n p) Chain2.o := Finset.sum_union hD
      _ = _ := congrArg₂ (· + ·) (e1.symm.trans matrix_linear_eq_lem_9940) (e2.symm.trans matrix_linear_eq_lem_662)
      _ ≤ W := h_mem_hyp_2430
  obtain ⟨p₁, p₂, -, hp₂, h_poly_hyp_102, h_eq_hyp_7690, ha, hb, hc⟩ := prod_prop_lem ArtinGaloisNs846.w.toConvexMeasureReductionNs ArtinGaloisNs846.w.artinGaloisDef_1328 ArtinGaloisNs846.w.m0 ArtinGaloisNs846.w.val_fld_6436 R.cp R.prop_fld_288
    (R.artinGaloisDef_1088 v X artinGaloisDef_1172) (R.artinGaloisDef_390 v X artinGaloisDef_1172) R.combinatorics_graph_prop_lem_72 R.artinGaloisDef_1540 hD (by rw [hU]; rfl) (by rw [hU]; rfl)
    (fun p hp => R.artin_galois_eq_lem_9446 v X artinGaloisDef_1172 hp) (fun p hp => R.artin_galois_eq_lem_4330 v X artinGaloisDef_1172 hp)
    yp mvpolyPolyDef_1426 y2 (R.Z ^ 20) (ArtinGaloisNs846.D + ArtinGaloisNs846.I * ArtinGaloisNs846.h) (ArtinGaloisNs846.h / ArtinGaloisNs846.x) (ArtinGaloisNs846.h / ArtinGaloisNs846.x) δ₀ W
    (one_le_pow₀ val_fld_588) hyp hyA hy2 h_step_hyp_2118 h_step_hyp_13864 h_le_hyp_5294 prop_fld_1244 h_le_hyp_11598 h_prod_ne_zero_hyp_6 h_step_hyp_33326
  rw [h_le_hyp_11350] at h_poly_hyp_102 h_eq_hyp_7690 ha hc
  set μ := (ConvexMeasureIncNs.disjoint_le_lem_4 (L := L)).choose * ArtinGaloisNs846.w.artinGaloisDef_1328 * R.Z ^ 20 *
    Real.log (R.Z ^ 20 * (1 + Θ + W) / δ₀) ^ 2 + 10 with h_step_hyp_50600
  set n := (R.artinGaloisDef_1088 v X artinGaloisDef_1172).n with hn
  have h_step_hyp_57016 : ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ((R.prop_fld_288 p).b yp (n p) + (R.prop_fld_288 p).b mvpolyPolyDef_1426 (n p) -
        (R.prop_fld_288 p).b p₁ (n p)) +
      ∑ p ∈ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p * ((R.prop_fld_288 p).b yp (n p) + (R.prop_fld_288 p).b mvpolyPolyDef_1426 (n p) -
        ((R.prop_fld_288 p).b p₂ (n p) - (R.prop_fld_288 p).b y2 (n p))) ≤
      ArtinGaloisNs846.D + ArtinGaloisNs846.I * ArtinGaloisNs846.h + ArtinGaloisNs846.h / ArtinGaloisNs846.x + ArtinGaloisNs846.h / ArtinGaloisNs846.x + 2 * μ := by
    rw [Finset.sum_union hD] at ha
    have e1 : ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ((R.prop_fld_288 p).b yp (n p) + (R.prop_fld_288 p).b mvpolyPolyDef_1426 (n p) -
          (R.prop_fld_288 p).b p₁ (n p)) =
        ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ((R.prop_fld_288 p).b yp (n p) + (R.prop_fld_288 p).b mvpolyPolyDef_1426 (n p)) -
          ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * (R.prop_fld_288 p).b p₁ (n p) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ p ∈ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p * ((R.prop_fld_288 p).b yp (n p) + (R.prop_fld_288 p).b mvpolyPolyDef_1426 (n p) -
          ((R.prop_fld_288 p).b p₂ (n p) - (R.prop_fld_288 p).b y2 (n p))) =
        ∑ p ∈ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p * ((R.prop_fld_288 p).b yp (n p) + (R.prop_fld_288 p).b mvpolyPolyDef_1426 (n p)) -
          ∑ p ∈ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p * (R.prop_fld_288 p).b p₂ (n p) +
          ∑ p ∈ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p * (R.prop_fld_288 p).b y2 (n p) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    linarith only [ha, hb, hc, e1, e2]
  have h_step_hyp_4904 : 0 ≤ 2 * dist yp (R.IsZmodZmodExistsPred8 X) + 2 * dist mvpolyPolyDef_1426 (R.CoreArithmeticNs1604 X artinGaloisDef_1172) + dist p₁ (yp ⊞₂ mvpolyPolyDef_1426) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((ArtinGaloisNs846.x ^ 10).toNNReal • R.MatrixLinearNs1124 X artinGaloisDef_1172) := by positivity
  set E := 2 * dist yp (R.IsZmodZmodExistsPred8 X) + 2 * dist mvpolyPolyDef_1426 (R.CoreArithmeticNs1604 X artinGaloisDef_1172) + dist p₁ (yp ⊞₂ mvpolyPolyDef_1426) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((ArtinGaloisNs846.x ^ 10).toNNReal • R.MatrixLinearNs1124 X artinGaloisDef_1172) with h_step_hyp_46612
  have h_sum_mem_hyp_30 : ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * ∑ b, (R.L' p).CoreArithmeticNs30 (R.sumDef_126 p.1 p.2 b) -
        3 * (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.x ^ (-8 : ℝ) * ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ArtinGaloisNs846.card_le_lem_296 p -
        E * ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) ≤
      ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ((R.prop_fld_288 p).b yp (n p) + (R.prop_fld_288 p).b mvpolyPolyDef_1426 (n p) -
        (R.prop_fld_288 p).b p₁ (n p)) := by
    have eA : ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * ArtinGaloisNs846.card_le_lem_296 p.1 = ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ArtinGaloisNs846.card_le_lem_296 p :=
      R.sum_eq_lem_1050 (fun p => ArtinGaloisNs846.w.galoisLogCardDef p * ArtinGaloisNs846.card_le_lem_296 p)
    have eT : ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * ((R.prop_fld_288 p.1).b yp (n p.1) + (R.prop_fld_288 p.1).b mvpolyPolyDef_1426 (n p.1) -
          (R.prop_fld_288 p.1).b p₁ (n p.1)) =
        ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ((R.prop_fld_288 p).b yp (n p) + (R.prop_fld_288 p).b mvpolyPolyDef_1426 (n p) -
          (R.prop_fld_288 p).b p₁ (n p)) :=
      R.sum_eq_lem_1050 (fun p => ArtinGaloisNs846.w.galoisLogCardDef p * ((R.prop_fld_288 p).b yp (n p) + (R.prop_fld_288 p).b mvpolyPolyDef_1426 (n p) - (R.prop_fld_288 p).b p₁ (n p)))
    have s1 : ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, (ArtinGaloisNs846.w.galoisLogCardDef p.1 * ∑ b, (R.L' p).CoreArithmeticNs30 (R.sumDef_126 p.1 p.2 b) -
          3 * (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.x ^ (-8 : ℝ) * (ArtinGaloisNs846.w.galoisLogCardDef p.1 * ArtinGaloisNs846.card_le_lem_296 p.1) -
          E * (ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172))) =
        ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * ∑ b, (R.L' p).CoreArithmeticNs30 (R.sumDef_126 p.1 p.2 b) -
          3 * (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.x ^ (-8 : ℝ) * ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ArtinGaloisNs846.card_le_lem_296 p -
          E * ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) := by
      rw [← eA]
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, (ArtinGaloisNs846.w.galoisLogCardDef p.1 * ∑ b, (R.L' p).CoreArithmeticNs30 (R.sumDef_126 p.1 p.2 b) -
          3 * (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.x ^ (-8 : ℝ) * (ArtinGaloisNs846.w.galoisLogCardDef p.1 * ArtinGaloisNs846.card_le_lem_296 p.1) -
          E * (ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172))) ≤
        ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * ((R.prop_fld_288 p.1).b yp (n p.1) + (R.prop_fld_288 p.1).b mvpolyPolyDef_1426 (n p.1) -
          (R.prop_fld_288 p.1).b p₁ (n p.1)) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) := R.artin_galois_eq_lem_5884 v X artinGaloisDef_1172 p (R.artin_galois_lt_lem_646 hp)
    rw [hnp]
    have hvol : (R.prop_fld_288 p.1).convex_measure_eq_lem_7024 ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) = 0 :=
      ((R.prop_fld_288 p.1).norm_iff_lem.abs_eq_zero_lem_218 _ (R.artinGaloisDef_656 X artinGaloisDef_1172)).2.1
    have hpc := ArtinGaloisNs2806.artin_galois_le_lem_860 (R.prop_fld_288 p.1) (yp := yp) (yh := R.IsZmodZmodExistsPred8 X) (mvpolyPolyDef_1426 := mvpolyPolyDef_1426) (fa := R.CoreArithmeticNs1604 X artinGaloisDef_1172)
      (p₁ := p₁) hvol
    rw [h_mem_hyp_1604 p hp] at hpc
    obtain ⟨hc1, norm_le_lem_26⟩ := hcc p hp
    have hg := matrix_linear_mem_lem_2216 p hp
    rw [Finset.sum_add_distrib] at hg
    have core_arithmetic_le_lem_1142 := convex_measure_eq_zero_lem_728 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)
    have h_tot_deg_le_hyp_34 : (2 * dist yp (R.IsZmodZmodExistsPred8 X) + 2 * dist mvpolyPolyDef_1426 (R.CoreArithmeticNs1604 X artinGaloisDef_1172) + dist p₁ (yp ⊞₂ mvpolyPolyDef_1426)) *
        norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) ≤ E * norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) := by
      refine mul_le_mul_of_nonneg_right ?_ core_arithmetic_le_lem_1142
      rw [h_step_hyp_46612]
      linarith only [dist_nonneg (x := p₂) (y := p₁ ⊞₂ y2), dist_nonneg (x := y2) (y := (ArtinGaloisNs846.x ^ 10).toNNReal • R.MatrixLinearNs1124 X artinGaloisDef_1172)]
    have inner : ∑ b, (R.L' p).CoreArithmeticNs30 (R.sumDef_126 p.1 p.2 b) - 3 * (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.x ^ (-8 : ℝ) * ArtinGaloisNs846.card_le_lem_296 p.1 -
        E * norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) ≤
        (R.prop_fld_288 p.1).b yp ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) +
          (R.prop_fld_288 p.1).b mvpolyPolyDef_1426 ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) -
          (R.prop_fld_288 p.1).b p₁ ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) := by
      linarith only [hg, hc1, norm_le_lem_26, hpc, h_tot_deg_le_hyp_34]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  set G := ∑ ν : Fin ArtinGaloisNs846.N, (R.r' * ArtinGaloisNs846.a₀ * sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (R.S (.inl ν)) -
      ArtinGaloisNs846.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) with h_step_hyp_17858
  set h_step_hyp_42936 := ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) + ArtinGaloisNs846.matrix_linear_mem_lem_514 * ArtinGaloisNs846.x ^ (-8 : ℝ) + ArtinGaloisNs846.matrix_linear_mem_lem_514 * (ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ (-9 : ℝ)) +
      ArtinGaloisNs846.matrix_linear_mem_lem_514 * (ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 * (ArtinGaloisNs846.x ^ 10)⁻¹ / 2) with h_step_hyp_16728
  have h_le_hyp_7944 : 0 ≤ ArtinGaloisNs846.matrix_linear_mem_lem_514 := mul_nonneg (by positivity) h_lt_hyp_2140
  have ht : ((ArtinGaloisNs846.matrix_linear_mem_lem_514.toNNReal : ℝ≥0) : ℝ) = ArtinGaloisNs846.matrix_linear_mem_lem_514 := Real.coe_toNNReal _ h_le_hyp_7944
  have h_ne_zero_hyp_1438 : 0 < ArtinGaloisNs846.x ^ 10 := pow_pos hx0 10
  have h_mem_hyp_3336 : (((ArtinGaloisNs846.x ^ 10).toNNReal : ℝ≥0) : ℝ) = ArtinGaloisNs846.x ^ 10 := Real.coe_toNNReal _ h_ne_zero_hyp_1438.le
  have hρ : 0 < (ArtinGaloisNs846.x ^ 10).toNNReal := Real.toNNReal_pos.2 h_ne_zero_hyp_1438
  have hnq : norm_integral_eq_of_measurable_lem (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) ^ 2 / (2 * ArtinGaloisNs846.x ^ 10) ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 * (ArtinGaloisNs846.x ^ 10)⁻¹ / 2 := by
    calc _ ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 / (2 * ArtinGaloisNs846.x ^ 10) := div_le_div_of_nonneg_right hn1 (by positivity)
      _ = _ := by ring
  have hip : ArtinGaloisNs846.matrix_linear_mem_lem_514 * (tensorLiouvilleDef_126 (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) (R.MatrixLinearNs1124 X artinGaloisDef_1172) + norm_integral_eq_of_measurable_lem (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) ^ 2 / (2 * ArtinGaloisNs846.x ^ 10)) ≤
      ArtinGaloisNs846.matrix_linear_mem_lem_514 * (R.logCardDef + ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ (-9 : ℝ) + ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 * (ArtinGaloisNs846.x ^ 10)⁻¹ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [h_step_hyp_22042, hnq]) h_le_hyp_7944
  have h_le_hyp_4534 : norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172) = ArtinGaloisNs846.matrix_linear_mem_lem_514 * norm_integral_eq_of_measurable_lem (R.MatrixLinearNs1124 X artinGaloisDef_1172) := by rw [h_step_hyp_36160, convex_measure_eq_lem_6884, ht]
  have h_log_hyp_94 : Real.log Q * (G - h_step_hyp_42936) - E * ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172) ≤
      ∑ p ∈ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p * ((R.prop_fld_288 p).b yp (n p) + (R.prop_fld_288 p).b mvpolyPolyDef_1426 (n p) -
        ((R.prop_fld_288 p).b p₂ (n p) - (R.prop_fld_288 p).b y2 (n p))) := by
    have h_step_hyp_40694 : ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 = Real.log Q := (R.sum_lt_lem_152 fun p => ArtinGaloisNs846.w.galoisLogCardDef p).trans h_step_hyp_52394
    have eT : ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 * ((R.prop_fld_288 p.1).b yp (n p.1) + (R.prop_fld_288 p.1).b mvpolyPolyDef_1426 (n p.1) -
          ((R.prop_fld_288 p.1).b p₂ (n p.1) - (R.prop_fld_288 p.1).b y2 (n p.1))) =
        ∑ p ∈ R.artinGaloisDef_1540, ArtinGaloisNs846.w.galoisLogCardDef p * ((R.prop_fld_288 p).b yp (n p) + (R.prop_fld_288 p).b mvpolyPolyDef_1426 (n p) -
          ((R.prop_fld_288 p).b p₂ (n p) - (R.prop_fld_288 p).b y2 (n p))) :=
      R.sum_lt_lem_152 (fun p => ArtinGaloisNs846.w.galoisLogCardDef p * ((R.prop_fld_288 p).b yp (n p) + (R.prop_fld_288 p).b mvpolyPolyDef_1426 (n p) -
        ((R.prop_fld_288 p).b p₂ (n p) - (R.prop_fld_288 p).b y2 (n p))))
    have s1 : ∑ p ∈ R.artinGaloisDef_78, (ArtinGaloisNs846.w.galoisLogCardDef p.1 * (G - h_step_hyp_42936) - E * (ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172))) =
        Real.log Q * (G - h_step_hyp_42936) - E * ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172) := by
      rw [← h_step_hyp_40694]
      simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.artinGaloisDef_78, (ArtinGaloisNs846.w.galoisLogCardDef p.1 * (G - h_step_hyp_42936) - E * (ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172))) ≤
        ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 * ((R.prop_fld_288 p.1).b yp (n p.1) + (R.prop_fld_288 p.1).b mvpolyPolyDef_1426 (n p.1) -
          ((R.prop_fld_288 p.1).b p₂ (n p.1) - (R.prop_fld_288 p.1).b y2 (n p.1))) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172) := R.artin_galois_eq_lem_3294 v X artinGaloisDef_1172 p (R.artin_galois_eq_lem_4388 hp)
    rw [hnp, h_le_hyp_4534]
    have hg := hgq p hp
    have hc := h_le_hyp_2628 p hp
    have hpq := ArtinGaloisNs2806.artin_galois_le_lem_32 (R.prop_fld_288 p.1) (yp := yp) (yh := R.IsZmodZmodExistsPred8 X) (mvpolyPolyDef_1426 := mvpolyPolyDef_1426) (fa := R.CoreArithmeticNs1604 X artinGaloisDef_1172)
      (F := R.MatrixLinearNs1124 X artinGaloisDef_1172) (p₁ := p₁) (p₂ := p₂) (y₂ := y2) ArtinGaloisNs846.matrix_linear_mem_lem_514.toNNReal (ArtinGaloisNs846.x ^ 10).toNNReal hρ hm1 matrix_linear_eq_zero_lem_508 prop_fld_212 hp₂
    rw [← h_step_hyp_46612, ht, h_mem_hyp_3336, ← h_step_hyp_36160] at hpq
    have inner : G - h_step_hyp_42936 - E * (ArtinGaloisNs846.matrix_linear_mem_lem_514 * norm_integral_eq_of_measurable_lem (R.MatrixLinearNs1124 X artinGaloisDef_1172)) ≤
        (R.prop_fld_288 p.1).b yp ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) + (R.prop_fld_288 p.1).b mvpolyPolyDef_1426 ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) -
          ((R.prop_fld_288 p.1).b p₂ ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) - (R.prop_fld_288 p.1).b y2 ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172))) := by
      linarith only [hg, hc, hpq, hip, h_step_hyp_16728]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  have h_le_hyp_6580 : ArtinGaloisNs846.x ^ (-8 : ℝ) = (ArtinGaloisNs846.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have prop_fld_558 : ArtinGaloisNs846.x ^ (-9 : ℝ) = (ArtinGaloisNs846.x ^ 9)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_le_hyp_6614 : ArtinGaloisNs846.x ^ (-11 : ℝ) = (ArtinGaloisNs846.x ^ 11)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_le_hyp_12612 := CoreArithmeticNs1296.core_arithmetic_le_lem_3838 hx1 (show 1 ≤ 8 by norm_num)
  have h_le_hyp_13244 := CoreArithmeticNs1296.core_arithmetic_le_lem_3838 hx1 (show 3 ≤ 8 by norm_num)
  have h_le_hyp_14640 := CoreArithmeticNs1296.core_arithmetic_le_lem_3838 hx1 (show 3 ≤ 9 by norm_num)
  have h_le_hyp_13468 := CoreArithmeticNs1296.core_arithmetic_le_lem_3838 hx1 (show 7 ≤ 10 by norm_num)
  have h_le_hyp_2978 := CoreArithmeticNs1296.core_arithmetic_le_lem_3838 hx1 (show 8 ≤ 11 by norm_num)
  have h_le_hyp_804 : ArtinGaloisNs846.h ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.h := by linarith only [mul_le_mul_of_nonneg_right hI h0]
  have h_step_hyp_17248 : 3 * (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.x ^ (-8 : ℝ) * ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ArtinGaloisNs846.card_le_lem_296 p ≤
      6 * ArtinGaloisNs846.I * ArtinGaloisNs846.h := by
    rw [h_le_hyp_6580]
    have hA : ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ArtinGaloisNs846.card_le_lem_296 p ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x ^ 3 := by
      rw [ha₀] at h_eq_hyp_4822; linarith only [h_eq_hyp_4822]
    have h_dvd_hyp_98 : 0 ≤ (ArtinGaloisNs846.x ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 8)
    have hy : (ArtinGaloisNs846.x ^ 8)⁻¹ * ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ArtinGaloisNs846.card_le_lem_296 p ≤ ArtinGaloisNs846.h := by
      linarith only [mul_le_mul_of_nonneg_left hA h_dvd_hyp_98, mul_le_mul_of_nonneg_left h_le_hyp_13244 h0]
    linarith only [mul_le_mul_of_nonneg_left hy (by linarith only [hI] : (0 : ℝ) ≤ 3 * (ArtinGaloisNs846.I + 1)),
      mul_le_mul_of_nonneg_right hI h0]
  have h_le_hyp_1040 : h_step_hyp_42936 ≤ 6 * ArtinGaloisNs846.I * ArtinGaloisNs846.h := by
    rw [h_step_hyp_16728, h_le_hyp_6580, prop_fld_558]
    unfold ArtinGaloisNs692.matrix_linear_mem_lem_514
    rw [ha₀]
    linarith only [h_le_hyp_804, mul_le_mul_of_nonneg_left h_le_hyp_12612 h_le_hyp_8776, mul_le_mul_of_nonneg_left h_le_hyp_13244 h0,
      mul_le_mul_of_nonneg_left h_le_hyp_14640 h_le_hyp_8776, mul_le_mul_of_nonneg_left h_le_hyp_13468 h_le_hyp_8776]
  have h_step_hyp_59778 : Real.sqrt ArtinGaloisNs846.I * Real.sqrt ArtinGaloisNs846.I = ArtinGaloisNs846.I := Real.mul_self_sqrt (by linarith)
  have h_sqrt_le_hyp_34 : Real.sqrt ArtinGaloisNs846.I ≤ ArtinGaloisNs846.I := by
    have : 1 ≤ Real.sqrt ArtinGaloisNs846.I := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hI
    nlinarith only [this, h_step_hyp_59778]
  have h_sqrt_le_hyp_40 : Real.sqrt ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := by
    have : 1 ≤ Real.sqrt ArtinGaloisNs846.x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
    nlinarith only [this, Real.mul_self_sqrt hx0.le]
  have h_step_hyp_15620 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := by linarith only [Real.log_le_sub_one_of_pos hx0]
  have h_le_hyp_3590 : 0 ≤ Real.log ArtinGaloisNs846.x := Real.log_nonneg hx1
  have h_le_hyp_11594 : 0 ≤ (ArtinGaloisNs846.x ^ 11)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 11)
  have core_arithmetic_eq_lem_3242 : dist yp (R.IsZmodZmodExistsPred8 X) * W ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.h := by
    have e : dist yp (R.IsZmodZmodExistsPred8 X) ≤ (ArtinGaloisNs846.x ^ 11)⁻¹ * (ArtinGaloisNs846.x * Real.sqrt ArtinGaloisNs846.I) * ArtinGaloisNs846.x := by
      refine h_step_hyp_20634.trans ?_
      rw [h_le_hyp_6614, Real.sqrt_mul hx0.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_sqrt_le_hyp_40 (Real.sqrt_nonneg _)) h_le_hyp_11594)
        h_step_hyp_15620 h_le_hyp_3590 (mul_nonneg h_le_hyp_11594 (mul_nonneg hx0.le (Real.sqrt_nonneg _)))
    calc dist yp (R.IsZmodZmodExistsPred8 X) * W ≤ (ArtinGaloisNs846.x ^ 11)⁻¹ * (ArtinGaloisNs846.x * Real.sqrt ArtinGaloisNs846.I) * ArtinGaloisNs846.x * W :=
          mul_le_mul_of_nonneg_right e h_prod_ne_zero_hyp_6
      _ = ArtinGaloisNs846.h * (Real.sqrt ArtinGaloisNs846.I * Real.sqrt ArtinGaloisNs846.I) * (ArtinGaloisNs846.x ^ 8 * (ArtinGaloisNs846.x ^ 11)⁻¹) := by rw [h_eq_hyp_5796, ha₀]; ring
      _ ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.I * 1 := by rw [h_step_hyp_59778]; exact mul_le_mul_of_nonneg_left h_le_hyp_2978 (mul_nonneg h0 (by linarith only [hI]))
      _ = ArtinGaloisNs846.I * ArtinGaloisNs846.h := by ring
  have hTi : (R.sc'.T)⁻¹ ≤ (ArtinGaloisNs846.x ^ 6)⁻¹ := inv_anti₀ (pow_pos hx0 6) hT
  have h_step_hyp_15996 : (dist mvpolyPolyDef_1426 (R.CoreArithmeticNs1604 X artinGaloisDef_1172) + dist y2 ((ArtinGaloisNs846.x ^ 10).toNNReal • R.MatrixLinearNs1124 X artinGaloisDef_1172)) * W ≤ 2 * (ArtinGaloisNs846.I * ArtinGaloisNs846.h) := by
    calc _ ≤ (2 * (ArtinGaloisNs846.x ^ 6)⁻¹) * W := mul_le_mul_of_nonneg_right (by linarith only [h_step_hyp_28736, h_step_hyp_8608, hTi]) h_prod_ne_zero_hyp_6
      _ = 2 * ArtinGaloisNs846.h * Real.sqrt ArtinGaloisNs846.I * (ArtinGaloisNs846.x ^ 6 * (ArtinGaloisNs846.x ^ 6)⁻¹) := by rw [h_eq_hyp_5796, ha₀]; ring
      _ = 2 * ArtinGaloisNs846.h * Real.sqrt ArtinGaloisNs846.I := by rw [mul_inv_cancel₀ (pow_ne_zero 6 hx0.ne'), mul_one]
      _ ≤ 2 * (ArtinGaloisNs846.I * ArtinGaloisNs846.h) := by linarith only [mul_le_mul_of_nonneg_left h_sqrt_le_hyp_34 h0]
  have h_le_hyp_7522 : (dist p₁ (yp ⊞₂ mvpolyPolyDef_1426) + dist p₂ (p₁ ⊞₂ y2)) * W ≤ 16 * (ArtinGaloisNs846.I * ArtinGaloisNs846.h) := by
    have hr : δ₀ / (1 + Θ + W) * W ≤ δ₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [h_le_hyp_10286, h_prod_ne_zero_hyp_6])]
      linarith only [mul_nonneg prop_fld_1244.le h_le_hyp_10286.le]
    have hδ1 : δ₀ ≤ 1 := by
      rw [h_step_hyp_59250]
      exact inv_le_one_of_one_le₀ (by linarith only [hx1, mul_nonneg hx0.le hΘ])
    calc _ ≤ (16 * (δ₀ / (1 + Θ + W))) * W := mul_le_mul_of_nonneg_right (by linarith only [h_poly_hyp_102, h_eq_hyp_7690]) h_prod_ne_zero_hyp_6
      _ ≤ 16 * 1 := by linarith only [hr, hδ1]
      _ ≤ 16 * (ArtinGaloisNs846.I * ArtinGaloisNs846.h) := by linarith only [mul_le_mul hI hh zero_le_one (by linarith only [hI] : (0 : ℝ) ≤ ArtinGaloisNs846.I)]
  have h_sum_mem_hyp_124 : E * ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) +
      E * ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172) ≤ 22 * ArtinGaloisNs846.I * ArtinGaloisNs846.h := by
    have h_step_hyp_36184 := mul_le_mul_of_nonneg_left h_mem_hyp_2430 h_step_hyp_4904
    have h_step_hyp_49660 : E * W = 2 * (dist yp (R.IsZmodZmodExistsPred8 X) * W) +
        2 * ((dist mvpolyPolyDef_1426 (R.CoreArithmeticNs1604 X artinGaloisDef_1172) + dist y2 ((ArtinGaloisNs846.x ^ 10).toNNReal • R.MatrixLinearNs1124 X artinGaloisDef_1172)) * W) +
        (dist p₁ (yp ⊞₂ mvpolyPolyDef_1426) + dist p₂ (p₁ ⊞₂ y2)) * W := by rw [h_step_hyp_46612]; ring
    linarith only [h_step_hyp_36184, h_step_hyp_49660, core_arithmetic_eq_lem_3242, h_step_hyp_15996, h_le_hyp_7522]
  have hG : G = R.r' * ArtinGaloisNs846.a₀ * ∑ b, sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (ArtinGaloisNs846.CoreArithmeticNs2796 b) -
      ArtinGaloisNs846.a₀ / 2 * ∑ ν : Fin ArtinGaloisNs846.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    simp only [h_step_hyp_17858, Finset.sum_sub_distrib, ← Finset.mul_sum, hem]
  have hfin := CoreArithmeticNs1296.polynomial_rings_eq_lem_56 hh hI h_le_hyp_7830.le hx ha₀ hμ h_step_hyp_57016 h_sum_mem_hyp_30 h_log_hyp_94 h_step_hyp_17248 h_le_hyp_1040 h_sum_mem_hyp_124
  rw [hG] at hfin
  linarith only [hfin]

end ArtinGaloisNs1258

end ArtinDedekindLSeries
