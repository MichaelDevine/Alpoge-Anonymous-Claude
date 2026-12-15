module

public import Proofs.ArtinGalois.ArtinGaloisNs1672LogCardLePart2
public import Proofs.ConvexMeasure.ArtinGaloisNs2342LogCardLe

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1672

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}
  (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant)

theorem log_card_le_lem_170 : (1 : ℝ) ≤ R.sc'.T := by
  rw [R.prop_fld_284]
  exact one_le_pow₀ (le_trans (by norm_num) R.prop_fld_1142)

theorem log_card_le_lem_68 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (ha : ArtinGaloisNs2378 ArtinGaloisNs846.w R.sc' R.matrixDef_284 R.B' m a)
    (hq : ConvexMeasureNs1540 ArtinGaloisNs846.w R.sc' m q) {X : towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D q} (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem (R.ℛ.matrix_linear_exists_lem_470 a q X) ^ 2 ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T + 1 := by
  have hc := R.prop_fld_838
  have h1 := ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_436 R.ℛ (by omega) (by omega) ha ha hq hX
  rw [convex_measure_eq_zero_lem_266] at h1
  have h_eq_hyp_8490 := (abs_le.mp h1).2
  obtain ⟨_, _, g, h_card_lt_hyp, _, hon⟩ := ha
  have val_fld_5822 := R.log_card_le_lem_170
  have h_prime_mem_hyp_6 : (0 : ℝ) < R.sc'.T := by linarith
  have h_le_hyp_7728 : (g.K : ℝ) * g.η ≤ Real.log R.sc'.T :=
    (Real.le_log_iff_exp_le h_prime_mem_hyp_6).2 h_card_lt_hyp.1.2.2.1
  have h_step_hyp_9926 : sumDef_634 m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T := by
    unfold sumDef_634
    calc ∑ τ, sumIntegralDef m (a τ) (a τ) ≤ ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, (m : ℝ) * Real.log R.sc'.T := by
          refine Finset.sum_le_sum fun τ _ => ?_
          refine le_trans (convex_measure_le_of_measurable_lem_44 (hon τ).2.1 (hon τ).2.2 (hon τ).1.1) ?_
          exact mul_le_mul_of_nonneg_left h_le_hyp_7728 (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_sum_hyp_8 : R.sc'.e * R.sc'.T ^ 2 ≤ 1 := by
    rw [R.e'_eq]
    have val_fld_1524 : R.sc'.T ^ 2 ≤ R.sc'.T ^ R.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 (by omega)
    have h_mem_hyp_1064 : (0 : ℝ) < R.sc'.T ^ R.matrixDef_284 := by positivity
    rw [inv_mul_le_iff₀ h_mem_hyp_1064, mul_one]
    exact val_fld_1524
  linarith

theorem log_card_le_lem_102 {X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q} {artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'}
    (h : R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172) (hT : ∀ k, ArtinGaloisNs2378 ArtinGaloisNs846.w R.sc' R.matrixDef_284 R.B' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)))
    (hA : ConvexMeasureNs1540 ArtinGaloisNs846.w R.sc' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q) :
    norm_integral_eq_of_measurable_lem (R.IsZmodZmodExistsPred8 X) ^ 2 ≤
      Fintype.card R.ArtinGaloisNs1844 * (Fintype.card (L ≃ₐ[ℚ] L) * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.sc'.T + 1) := by
  have := ArtinGaloisNs846.val_fld_724
  have h1 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o k => X k o) (fun o b => artinGaloisDef_1172 b o)) := h
  have h_step_hyp_25760 : MatrixLinearNs1134 (fun o k => X k o) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h1
  have hs := ArtinDedekindLSeries.ArtinGaloisNs2342.sum_eq_lem_1196 ArtinGaloisNs846.w h_step_hyp_25760 (fun k => R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) ArtinGaloisNs846.q (X k))
    (fun k => R.ℛ.coreArithmeticDef_824 (X k) (hT k) hA (R.artin_galois_prop_lem_736 h k)) (fun k => R.ℛ.fix (X k) (hT k) hA (R.artin_galois_prop_lem_736 h k))
  rw [show R.IsZmodZmodExistsPred8 X = core_arithmetic_prop_lem_1546 Finset.univ (fun k => R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) ArtinGaloisNs846.q (X k)) from rfl, hs]
  calc ∑ k, norm_integral_eq_of_measurable_lem (R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) ArtinGaloisNs846.q (X k)) ^ 2
      ≤ ∑ _k : R.ArtinGaloisNs1844, ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.sc'.T + 1) :=
        Finset.sum_le_sum fun k _ => R.log_card_le_lem_68 (hT k) hA (R.artin_galois_prop_lem_736 h k)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem log_card_le_lem_192 {X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q} {artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'}
    (h : R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172) :
    norm_integral_eq_of_measurable_lem (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ^ 2 ≤ Fintype.card R.ArtinGaloisNs1844 * Fintype.card ArtinGaloisNs846.w.D * Real.log ArtinGaloisNs846.q := by
  have := ArtinGaloisNs846.val_fld_724
  have hL := R.artin_galois_eq_lem_2462 h
  rw [show R.CoreArithmeticNs1604 X artinGaloisDef_1172 = IsMvpolyPolyIdealEqZeroPred12 ArtinGaloisNs846.w.W _ from rfl, convex_measure_eq_lem_5852 hL]
  refine le_trans (AnalyticZeroFree.log_card_sum_le_lem_20 hL) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

end ArtinDedekindLSeries.ArtinGaloisNs1672
