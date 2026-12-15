module
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGalois196
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart8
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart10
public import Proofs.ArtinGalois.ArtinGaloisNs66MatrixLinearLe
public import Proofs.ArtinGalois.ArtinGaloisNs66WittSubspaceEq
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.CoreArithmetic.PolynomialRingsNs2332Swap
public import Proofs.CoreArithmetic.PolynomialRingsNs2332WittSubspace534


@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2442

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L}
  {S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p}

def schemesCurvesDef_666 (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) : ℝ :=
  Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)

def expDef_46 (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) : ℝ :=
  (1 - Real.exp (-g.η)) * (((p.1.P : ℕ) : ℝ) ^ Q.b * g.β)

def artinGaloisDef_1348 (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) : ℝ :=
  (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)

def artinGaloisDef_206 (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) : ℝ :=
  ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.val_fld_6330 + g.β * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))

def artinGaloisDef_1610 (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) : ℝ :=
  artinGaloisDef_206 Q + schemesCurvesDef_666 Q * norm_integral_eq_of_measurable_lem (S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) * Q.D.artinGaloisDef_346

def primeDef_204 (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) : ℝ :=
  Q.E.artinGaloisDef_346 + √(2 * Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / Q.E.cur.k) / Q.E.MatrixLinearNs2022.MatrixLinearNs298

theorem tensor_liouville_eq_lem_944 (P : Nat.Primes) (j : ℕ) :
    (primePrimeDef_4 P).up j ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := AnalyticZeroFree.Field.PolynomialRingsNs2332.artin_galois_eq_lem_1696 (K := PrimeZmodPrimeStruct P) (p := (P : ℕ)) j (0 : PrimeZmodPrimeStruct P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem artin_galois_eq_of_prime_lem (P : Nat.Primes) (j : ℕ) : (primePrimeDef_4 P).up j OnePoint.infty = OnePoint.infty := rfl

theorem artin_galois_eq_lem_6282 (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) (s : OnePoint (PrimeZmodPrimeStruct p.1.P)) :
    Q.artinGaloisDef_196.convex_measure_eq_lem_120 s = Q.D.polynomialRingsDef_44.convex_measure_eq_lem_120 ((primePrimeDef_4 p.1.P).up Q.b s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact AnalyticZeroFree.Field.PolynomialRingsNs2332.matrix_eq_lem_2380 (K := PrimeZmodPrimeStruct p.1.P) (p := (p.1.P : ℕ)) Q.b Q.D.polynomialRingsDef_44 s

theorem artin_galois_eq_lem_1808 (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) (s : OnePoint (PrimeZmodPrimeStruct p.1.P)) :
    Q.IsArtinGaloisExistsPred100.convex_measure_eq_lem_120 s = Q.E.polynomialRingsDef_44.convex_measure_eq_lem_120 ((primePrimeDef_4 p.1.P).up Q.b' s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact AnalyticZeroFree.Field.PolynomialRingsNs2332.matrix_eq_lem_2380 (K := PrimeZmodPrimeStruct p.1.P) (p := (p.1.P : ℕ)) Q.b' Q.E.polynomialRingsDef_44 s

theorem artin_galois_le_lem_1694 (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) : 1 ≤ g.β :=
  (one_le_pow₀ (by linarith [sc.artin_galois_le_lem_1846] : (1 : ℝ) ≤ sc.T)).trans D.exp_eventually_lem_18.1.2.2.2.1

theorem artin_galois_le_lem_1616 {T : ℝ} (hT : 1 ≤ T) {k : ℤ} (hk : 1 ≤ k) : T ^ (-k) ≤ T⁻¹ := by
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hT (by omega)

theorem artin_galois_ne_zero_lem_792 {T : ℝ} (hT : 1 ≤ T) : T ^ 2 * T ^ (-8 : ℤ) ≤ T⁻¹ := by
  have val_fld_2864 : T ≠ 0 := (by linarith : (0 : ℝ) < T).ne'
  have h : T ^ 2 * T ^ (-8 : ℤ) = T ^ (-6 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ val_fld_2864]
    norm_num
  rw [h]
  exact artin_galois_le_lem_1616 hT (by norm_num)

theorem exp_le_lem_396 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem artin_galois_le_of_exp_lem_2 (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    expDef_46 Q * tensorLiouvilleDef_126 Q.artinGaloisDef_196 Q.IsArtinGaloisExistsPred100 ≤ expDef_46 Q * tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef Q.u') +
      (schemesCurvesDef_666 Q * Q.val_fld_6330 + ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o) +
      primeDef_204 Q * (schemesCurvesDef_666 Q * norm_integral_eq_of_measurable_lem (S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) + expDef_46 Q * norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀))) +
      norm_integral_eq_of_measurable_lem Q.IsArtinGaloisExistsPred100 * √(expDef_46 Q ^ 2 * artinGaloisDef_1348 Q + 2 * expDef_46 Q * artinGaloisDef_1610 Q) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : 1 ≤ g.β := artin_galois_le_lem_1694 Q.D
  have h_lt_hyp_1032 : 0 < g.η := g.val_fld_6058
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hPb : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
  have h_le_hyp_7020 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
  have hlo : g.β ≤ Q.D.lo := Q.D.convex_measure_le_lem_1784
  have h_le_hyp_15048 : 0 < Q.D.lo := by linarith
  have h_eq_hyp_7790 : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have h_step_hyp_48892 : 0 ≤ Q.D.o := by
    unfold ArtinGaloisNs750.o
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (zpow_nonneg (by linarith) _)
  obtain ⟨θ, h_cont_hyp_32⟩ : ∃ t : ℝ≥0, (t : ℝ) = Real.exp (-g.η) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
  obtain ⟨h_step_hyp_15422, h_step_hyp_36886⟩ : ∃ t : ℝ≥0, (t : ℝ) = Q.D.lo := ⟨⟨_, h_le_hyp_15048.le⟩, rfl⟩
  obtain ⟨norm_iff_lem_82, core_arithmetic_prop_lem_3428⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨_, by linarith⟩, rfl⟩
  obtain ⟨MatrixLinearNs1132, h_mem_hyp_3346⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_1972, h_eq_hyp_5106⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  have h_eq_hyp_3312 : (MatrixLinearNs1132 : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b := by rw [h_mem_hyp_3346]; norm_cast
  have h_eq_hyp_6754 : (h_step_hyp_1972 : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b' := by rw [h_eq_hyp_5106]; norm_cast
  have h_ne_zero_hyp_2022 : 0 < θ := by rw [← NNReal.coe_pos, h_cont_hyp_32]; exact Real.exp_pos _
  have h_le_hyp_10488 : θ < 1 := by
    rw [← NNReal.coe_lt_coe, h_cont_hyp_32, NNReal.coe_one]; have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith); rwa [Real.exp_zero] at h
  have h_ne_zero_hyp_1202 : (θ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr h_ne_zero_hyp_2022).ne'
  have h_ne_zero_hyp_1918 : 0 < MatrixLinearNs1132 := by rw [← NNReal.coe_pos, h_eq_hyp_3312]; linarith
  have h_lt_hyp_306 : 0 < h_step_hyp_1972 := by rw [← NNReal.coe_pos, h_eq_hyp_6754]; linarith
  have h_lt_hyp_1510 : 0 < norm_iff_lem_82 := by rw [← NNReal.coe_pos, core_arithmetic_prop_lem_3428]; linarith
  obtain ⟨s, hs⟩ : ∃ t : ℝ≥0, t = θ * (MatrixLinearNs1132 * h_step_hyp_15422) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ t : ℝ≥0, t = (1 - θ) * (MatrixLinearNs1132 * norm_iff_lem_82) := ⟨_, rfl⟩
  have mvpoly_poly_supp_mem_lem_114 : (s : ℝ) = schemesCurvesDef_666 Q := by
    unfold schemesCurvesDef_666; rw [hs, NNReal.coe_mul, NNReal.coe_mul, h_cont_hyp_32, h_eq_hyp_3312, h_step_hyp_36886]
  have h_step_hyp_10716 : (ε : ℝ) = expDef_46 Q := by
    unfold expDef_46
    rw [hε, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub h_le_hyp_10488.le, NNReal.coe_one, h_cont_hyp_32, h_eq_hyp_3312, core_arithmetic_prop_lem_3428]
  have hε0 : 0 < ε := by rw [hε]; exact mul_pos (tsub_pos_of_lt h_le_hyp_10488) (mul_pos h_ne_zero_hyp_1918 h_lt_hyp_1510)
  have h_step_hyp_42188 : Q.D.IsConvexMeasureExistsPred2 Q.D.c₀ = ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    unfold ArtinGaloisNs750.IsConvexMeasureExistsPred2; rw [Q.D.val_fld_3358, _root_.smul_zero, map_zero]
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.val_fld_3358, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, h_step_hyp_53970, hpr, hx⟩ := Q.prop_fld_620 Q.D.c₀
  have h_step_hyp_13434 : FilteredRingGrading.ConvexMeasureShiftNs (S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) (S.zmodZmodDef Q.prop_fld_2348) := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_prop_lem_1314 S Q.val_fld_3818 Q.val_fld_2640 Q.val_fld_1122
  have hkx := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_10246 S Q.val_fld_3818 Q.val_fld_2640 Q.val_fld_1122 Q.val_fld_2110
  have hku := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_10246 S Q.val_fld_3818 Q.val_fld_2640 Q.val_fld_1122 Q.val_fld_3876
  have h1 : (s : ℝ) * (Q.D.sumDef_244 + Q.val_fld_6330) / θ - artinGaloisDef_206 Q ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (θ⁻¹ • (s • S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X)) Q.artinGaloisDef_196 := by
    have he : θ⁻¹ • (s • S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) = MatrixLinearNs1132 • (h_step_hyp_15422 • S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) := by
      rw [smul_smul, smul_smul, hs, ← mul_assoc, inv_mul_cancel₀ h_ne_zero_hyp_2022.ne', one_mul]
    rw [he, h_mem_hyp_3346, (Q.matrix_linear_eq_lem_13182 _ _).1, tensor_liouville_eq_lem_944]
    have hc : (h_step_hyp_15422 : ℝ) * Q.D.sumDef_244 - Q.D.o ≤
        ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (h_step_hyp_15422 • S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) Q.D.polynomialRingsDef_44 :=
      Q.D.matrix_linear_eq_zero_lem_292 h_step_hyp_15422 (by rw [h_step_hyp_36886])
    have h_le_hyp_11650 : (s : ℝ) * (Q.D.sumDef_244 + Q.val_fld_6330) / θ = ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.lo * (Q.D.sumDef_244 + Q.val_fld_6330)) := by
      rw [div_eq_iff h_ne_zero_hyp_1202, hs, NNReal.coe_mul, NNReal.coe_mul, h_eq_hyp_3312, h_step_hyp_36886]; ring
    rw [h_le_hyp_11650]
    rw [h_step_hyp_36886] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have core_arithmetic_eq_lem_23628 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (g.β * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) (by linarith [convex_measure_eq_zero_lem_728 (S.zmodZmodDef (Q.xs Q.D.c₀))])) h_eq_hyp_7790)
    unfold artinGaloisDef_206
    linarith
  have matrix_linear_eq_lem_6442 : ε / (1 - θ) = MatrixLinearNs1132 * norm_iff_lem_82 := by
    rw [hε]; exact mul_div_cancel_left₀ _ (tsub_pos_of_lt h_le_hyp_10488).ne'
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) ^ 2 - artinGaloisDef_206 Q ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) ((ε / (1 - θ)) • S.zmodZmodDef (Q.xs Q.D.c₀)) Q.artinGaloisDef_196 := by
    rw [matrix_linear_eq_lem_6442, NNReal.coe_mul, h_eq_hyp_3312, core_arithmetic_prop_lem_3428, mul_smul, h_mem_hyp_3346, (Q.matrix_linear_eq_lem_13182 _ _).1, tensor_liouville_eq_lem_944]
    have hc := Q.D.artin_galois_prop_of_log_lem_12 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ h_step_hyp_53970 hpr (Q.xs Q.D.c₀) hx norm_iff_lem_82
      (by rw [core_arithmetic_prop_lem_3428]; exact Q.D.MatrixLinearNs2022.prop_fld_398)
    rw [h_step_hyp_42188, core_arithmetic_prop_lem_3428] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have core_arithmetic_eq_lem_23628 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.val_fld_6330) :=
      mul_nonneg (by linarith) (add_nonneg h_step_hyp_48892 (mul_nonneg h_le_hyp_15048.le Q.prop_fld_2312))
    unfold artinGaloisDef_206
    linarith
  have h3 : tensorLiouvilleDef_126 (s • S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) (S.zmodZmodDef (Q.xs Q.D.c₀)) ≤ (s : ℝ) * (Q.D.sumDef_244 + Q.val_fld_6330) := by
    rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_500, hkx.2.1]
    exact mul_le_mul_of_nonneg_left Q.val_fld_2914 s.2
  have h4 : dist (Q.artinGaloisDef_196.convex_measure_eq_lem_120 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P))) (S.zmodZmodDef (Q.xs Q.D.c₀)) ≤ Q.D.artinGaloisDef_346 := by
    rw [artin_galois_eq_lem_6282, tensor_liouville_eq_lem_944, ← h_step_hyp_42188]
    exact Q.D.artin_galois_prop_of_log_lem_6 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ h_step_hyp_53970 hpr _ hx
  have h_eq_hyp_1620 := AnalyticZeroFree.Field.PolynomialRingsNs2332.wittSubspaceDef_534 (p.1.P : ℕ) ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) θ ε h_ne_zero_hyp_2022 h_le_hyp_10488 hε0
    h1 h2 h3 h4
  have h_eq_hyp_1594 : (ε : ℝ) * norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) ^ 2 - artinGaloisDef_1610 Q ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (s • S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X ⊞₂ ε • S.zmodZmodDef (Q.xs Q.D.c₀)) Q.artinGaloisDef_196 -
        ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (s • S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) Q.artinGaloisDef_196 := by
    have hle : (ε : ℝ) * norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) ^ 2 - artinGaloisDef_1610 Q ≤
        (ε : ℝ) * norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) ^ 2 - artinGaloisDef_206 Q - norm_integral_eq_of_measurable_lem (s • S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) * Q.D.artinGaloisDef_346 := by
      rw [convex_measure_eq_lem_6884]
      unfold artinGaloisDef_1610
      rw [← mvpoly_poly_supp_mem_lem_114]
      linarith
    exact hle.trans h_eq_hyp_1620
  have hζ : norm_integral_eq_of_measurable_lem Q.artinGaloisDef_196 ^ 2 ≤ norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) ^ 2 + artinGaloisDef_1348 Q := by
    rw [(Q.artin_galois_eq_lem_8462 (S.zmodZmodDef Q.u')).1]
    unfold artinGaloisDef_1348
    exact Q.D.artin_galois_le_of_log_lem_2 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ h_step_hyp_53970 hpr _ hx
  obtain ⟨t, ht⟩ : ∃ u : ℝ≥0, u = s / h_step_hyp_1972 := ⟨_, rfl⟩
  have hst : s = h_step_hyp_1972 * t := by rw [ht, mul_div_assoc', eq_div_iff h_lt_hyp_306.ne', mul_comm]
  have htc : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (t : ℝ) = (s : ℝ) := by rw [hst, NNReal.coe_mul, h_eq_hyp_6754]
  have artin_galois_eq_lem_4258 : (s : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) := mvpoly_poly_supp_mem_lem_114
  have h_le_hyp_10630 : Q.E.hi ≤ t := by
    have h := hb
    rw [← artin_galois_eq_lem_4258, ← htc] at h
    exact le_of_mul_le_mul_left h (by linarith)
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := le_trans (h_le_hyp_2972.trans (Q.E.convex_measure_le_lem_1784.trans Q.E.lo_le)) h_le_hyp_10630
  have primeSpectrumIdealPrimeDef : (t : ℝ) ≤ s := by
    rw [← htc]; exact le_mul_of_one_le_left t.2 h_le_hyp_7020
  have h_ne_zero_hyp_1822 : (s : ℝ) ≤ g.β * Q.MvpolyPolyStruct30 := by
    rw [artin_galois_eq_lem_4258]
    have h_step_hyp_34214 : Real.exp (-g.η) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
    have ha : ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi :=
      mul_le_mul_of_nonneg_left Q.D.lo_le (by linarith)
    have hc : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo := mul_nonneg (by linarith) h_le_hyp_15048.le
    have hd := mul_le_of_le_one_left hc h_step_hyp_34214
    linarith [Q.val_fld_5628.1]
  have hZT : Q.MvpolyPolyStruct30 ≤ sc.T ^ 2 := by
    have h := Q.prop_fld_2062
    have h' : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_two] at h'
    linarith
  have htT : (t : ℝ) ≤ g.β * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left hZT (by linarith : (0 : ℝ) ≤ g.β)
    linarith
  have hcz : (t : ℝ) * Q.E.sumDef_106 - Q.E.o ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (t • S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) Q.E.polynomialRingsDef_44 - Q.E.polynomialRingsDef_44.matrix_linear_le_lem_12 := by
    have h := Q.E.artin_galois_le_lem_2020 t (by exact_mod_cast core_arithmetic_eq_lem_1284) h_le_hyp_10630 htT
    rw [Q.X_eq] at h
    exact h
  have h_step_hyp_48522 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.sumDef_106 - Q.E.o) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (s • S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) Q.IsArtinGaloisExistsPred100 - Q.IsArtinGaloisExistsPred100.matrix_linear_le_lem_12 := by
    rw [hst, mul_smul, h_eq_hyp_5106, (Q.matrix_linear_eq_lem_13182 _ _).2, tensor_liouville_eq_lem_944, Q.core_arithmetic_ne_zero_lem_58.2]
    have := mul_le_mul_of_nonneg_left hcz (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b')
    linarith
  obtain ⟨V₁, hV₁, h_step_hyp_42662, hx₁⟩ := Q.prop_fld_1694 Q.v₁
  have h_eq_hyp_3240 := h_step_hyp_42662
  rw [← Q.val_fld_4746] at h_eq_hyp_3240
  have h_step_hyp_26934 : dist (Q.IsArtinGaloisExistsPred100.convex_measure_eq_lem_120 OnePoint.infty) (S.zmodZmodDef Q.u') ≤ primeDef_204 Q := by
    rw [artin_galois_eq_lem_1808, artin_galois_eq_of_prime_lem]
    exact Q.E.artin_galois_le_lem_3070 (fun q hq => Q.E.artin_galois_le_lem_1566 Q.v₁ V₁ hV₁ h_eq_hyp_3240 (Q.us Q.v₁) hx₁ Q.val_fld_6330
      Q.prop_fld_2312 Q.val_fld_172 q hq) Q.u' Q.val_fld_6248
  have hβ' : -((s : ℝ) * (Q.E.sumDef_106 + Q.val_fld_6330)) ≤ tensorLiouvilleDef_126 (S.zmodZmodDef Q.u') (s • S.zmodZmodDef Q.prop_fld_2348) := by
    have hsum := (h_step_hyp_13434.polynomial_rings_iff_lem_330 (S.zmodZmodDef Q.u')).1 hku.1
    have hip : tensorLiouvilleDef_126 (S.zmodZmodDef Q.u') (S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) ≤ Q.E.sumDef_106 + Q.val_fld_6330 := by rw [hku.2.1]; exact Q.val_fld_4876
    have h7 : tensorLiouvilleDef_126 (S.zmodZmodDef Q.u') (S.zmodZmodDef Q.prop_fld_2348) = -tensorLiouvilleDef_126 (S.zmodZmodDef Q.u') (S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [convex_measure_eq_lem_5064, h7, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hip s.2
  have h_step_hyp_14074 := AnalyticZeroFree.Field.PolynomialRingsNs2332.swap (p.1.P : ℕ) ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) OnePoint.infty ε
    (h_step_hyp_13434.smul s) (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_2440 h_step_hyp_13434 hkx.1 s) h_eq_hyp_1594 hζ Q.artin_galois_eq_lem_942.2 h_step_hyp_48522 h_step_hyp_26934 hβ'
  have key : (ε : ℝ) * tensorLiouvilleDef_126 Q.artinGaloisDef_196 Q.IsArtinGaloisExistsPred100 ≤ (ε : ℝ) * tensorLiouvilleDef_126 (S.zmodZmodDef Q.u') (S.zmodZmodDef (Q.xs Q.D.c₀)) +
      (s : ℝ) * (Q.E.sumDef_106 + Q.val_fld_6330) - ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.sumDef_106 - Q.E.o) +
      primeDef_204 Q * (norm_integral_eq_of_measurable_lem (s • S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) + (ε : ℝ) * norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀))) +
      norm_integral_eq_of_measurable_lem Q.IsArtinGaloisExistsPred100 * √((ε : ℝ) ^ 2 * artinGaloisDef_1348 Q + 2 * (ε : ℝ) * artinGaloisDef_1610 Q) := h_step_hyp_14074
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_500 (S.zmodZmodDef Q.u')] at key
  rw [← h_step_hyp_10716, ← mvpoly_poly_supp_mem_lem_114]
  have h_witt_hyp_30 : (s : ℝ) * Q.E.sumDef_106 = ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.sumDef_106) := by rw [← htc]; ring
  linarith

end ArtinGaloisNs2442

end ArtinDedekindLSeries.ArtinGaloisNs66
