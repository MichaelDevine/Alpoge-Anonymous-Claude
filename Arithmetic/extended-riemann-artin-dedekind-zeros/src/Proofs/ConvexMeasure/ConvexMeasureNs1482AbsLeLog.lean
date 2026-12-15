module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureConeNs20ConeConvexMeasureLe
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ConvexMeasureConeNs20

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

set_option maxHeartbeats 800000 in
theorem abs_le_of_log_zmod_lem (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : IsTendstoEqPred20 sc) (h_step_hyp_578 : w.ConvexMeasureNs1206 sc Q a)
    (h_step_hyp_60576 : w.ConvexMeasureNs1206 sc Q b)
    (h_step_hyp_1282 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (a + b))) {h_step_hyp_55514 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (a + b))} (h_step_hyp_7920 : AbsZmodStruct2 h_step_hyp_55514)
    {ζ : ZmodLogZmodStruct w sc q a} {ζ' : ZmodLogZmodStruct w sc q b} (hζ : AbsZmodStruct2 ζ) (hζ' : AbsZmodStruct2 ζ')
    {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) : |tensorLiouvilleDef_126 (ζ.Y X) (ζ'.Y X) - sumIntegralDef sc.n a b| ≤ tendstoDef sc 2 ^ 2 / 100 := by
  classical
  obtain ⟨val_fld_2864, h_le_hyp_15186, he⟩ := hT
  have h_step_hyp_20182 := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_step_hyp_20182
  have val_fld_5822 : 1 ≤ sc.T := le_trans (by norm_num) h_step_hyp_20182
  obtain ⟨S, h_step_hyp_43226⟩ : ∃ S : ℝ, S = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  obtain ⟨t, h_step_hyp_45322⟩ : ∃ t : ℝ, t = sc.T ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
  have val_fld_2704 : (10 : ℝ) ^ 5 ≤ S := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) val_fld_2864 (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = (10 : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast (10 : ℝ) 5000, ← Real.rpow_mul (by norm_num),
        show ((5000 : ℕ) : ℝ) * (1 / 1000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h_step_hyp_43226]; linarith
  have hS1 : 1 ≤ S := le_trans (by norm_num) val_fld_2704
  have h_le_hyp_4976 : (1600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) val_fld_2864
  clear val_fld_2864
  have h_le_hyp_11148 : S ≤ S ^ 2 := by nlinarith
  have hsq : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ S + 1 → r ≤ 2 * S := fun r hr h => by
    rcases le_or_gt r (2 * S) with h' | hc
    · exact h'
    · exfalso
      linarith only [mul_lt_mul' hc.le hc (by linarith : (0 : ℝ) ≤ 2 * S) (by linarith : (0 : ℝ) < r), h, hS1, h_le_hyp_11148]
  have val_fld_6544 : S ^ 2 ≤ sc.T := by
    rw [h_step_hyp_43226, ← Real.rpow_two, ← Real.rpow_mul h_lt_hyp_1728.le]
    calc sc.T ^ (1 / 1000 * 2 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have matrix_linear_exists_lem_1318 : 0 < t := by rw [h_step_hyp_45322]; exact Real.rpow_pos_of_pos h_lt_hyp_1728 _
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := by rw [h_step_hyp_45322]; exact Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have matrix_linear_prop_lem_1010 : sc.T⁻¹ = t ^ 4 := by
    rw [h_step_hyp_45322, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le,
      show (-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have h_step_hyp_8504 : 1 / sc.T = t ^ 4 := by rw [one_div, matrix_linear_prop_lem_1010]
  have h_ne_hyp_304 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one matrix_linear_exists_lem_1318.le core_arithmetic_eq_lem_1284 (by norm_num)
  have polynomial_rings_eq_lem_2624 : t ^ 2 ≤ t := by nlinarith
  have h_le_hyp_8806 : t ^ 4 ≤ 1 := by linarith
  have h_log_le_hyp_412 : Real.log Q ≤ S := by rw [h_step_hyp_43226]; exact h_step_hyp_55370
  have h_step_hyp_6958 : 2 * S ≤ S ^ 2 := by nlinarith
  have h_log_hyp_64 : Real.log Q ≤ sc.T / 2 := by linarith
  have h_log_le_hyp_628 : sc.n * Real.log sc.Y ≤ S := by rw [h_step_hyp_43226]; exact h_le_hyp_15186
  have h_ideal_eq_hyp_18 : 100 * sc.e * sc.T ≤ t ^ 4 ∧ 1600 * (sc.e * sc.T) ≤ (sc.T ^ 2)⁻¹ := by
    have deriv_coeff_nat_deg_le_lem_6 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg h_lt_hyp_1728.le]; norm_cast
    have h1 : sc.e * sc.T ≤ (sc.T ^ 20)⁻¹ * sc.T :=
      mul_le_mul_of_nonneg_right (he.trans deriv_coeff_nat_deg_le_lem_6.le) h_lt_hyp_1728.le
    have h_eq_hyp_1574 : (sc.T ^ 20)⁻¹ * sc.T = (sc.T ^ 19)⁻¹ := by field_simp
    have hp : 1600 * sc.T ^ 2 ≤ sc.T ^ 19 := by
      have : sc.T ≤ sc.T ^ 17 := le_self_pow₀ val_fld_5822 (by norm_num)
      calc 1600 * sc.T ^ 2 ≤ sc.T ^ 17 * sc.T ^ 2 := by gcongr; linarith
        _ = sc.T ^ 19 := by ring
    have h2 : 1600 * (sc.T ^ 19)⁻¹ ≤ (sc.T ^ 2)⁻¹ := by
      rw [show (1600 : ℝ) * (sc.T ^ 19)⁻¹ = 1600 / sc.T ^ 19 by ring, show (sc.T ^ 2)⁻¹ = 1 / sc.T ^ 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h3 : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ h_lt_hyp_1728 (by nlinarith)
    rw [h_eq_hyp_1574] at h1
    have h_le_hyp_14606 : 0 ≤ sc.e * sc.T := mul_nonneg sc.polynomial_rings_lt_lem_40.le h_lt_hyp_1728.le
    constructor <;> linarith
  obtain ⟨h_le_hyp_11280, h_step_hyp_13440⟩ := h_ideal_eq_hyp_18
  obtain ⟨B, h_ne_zero_hyp_2002, hBX⟩ := MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (ZMod Q) hX.1
  have h_step_hyp_18170 : MatrixLinearNs1134 (fun o => (B o, X o)) := convex_measure_iff_lem_102.2 ⟨h_ne_zero_hyp_2002, hX, hBX⟩
  have hB' : MatrixLinearNs1134 (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) := by
    have h := Indep.wittSubspaceDef_454 h_ne_zero_hyp_2002 hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h.1
  have h_coeff_nat_deg_eq_hyp_2 : Loc B := h_ne_zero_hyp_2002.1
  have h_eq_hyp_7876 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) := convex_measure_eq_lem_3042 h_coeff_nat_deg_eq_hyp_2
  have hFf : ConvexMeasureConeNs2 B (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) := convex_measure_eq_lem_6708 h_coeff_nat_deg_eq_hyp_2
  have hH : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ^ 2 = Real.log Q := by
    rw [convex_measure_eq_lem_5852 h_coeff_nat_deg_eq_hyp_2, MatrixLinearNs1134.H h_ne_zero_hyp_2002, ZMod.card]
  have h_step_hyp_36826 : ∀ p : w.A.M.F, ConvexMeasureConeNs2 X p → tensorLiouvilleDef_126 p (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) = 0 := fun p hp => by
    have h := ConvexMeasureNs878.convex_measure_eq_lem_3396 hBX h_eq_hyp_7876 hFf (convex_measure_eq_lem_4236 (w := w) X) hp
    rw [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578] at h
    rw [convex_measure_eq_lem_500]; exact h
  have coreArithmeticDef_2748 := ζ.cell Q hQ h_log_hyp_64 h_step_hyp_578 B X h_step_hyp_18170
  have artinGaloisDef_92 := ζ'.cell Q hQ h_log_hyp_64 h_step_hyp_60576 B X h_step_hyp_18170
  have matrixDef_390 := h_step_hyp_55514.cell Q hQ h_log_hyp_64 h_step_hyp_1282 B X h_step_hyp_18170
  have fx : ConvexMeasureConeNs2 X (ζ.Y X) := ζ.fix X hX
  have polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 X (ζ'.Y X) := ζ'.fix X hX
  have polynomial_rings_iff_lem_218 : ConvexMeasureConeNs2 X (h_step_hyp_55514.Y X) := h_step_hyp_55514.fix X hX
  have norm_le_lem := h_step_hyp_578.abs_le_of_zmod_lem w hB'
  have matrix_linear_le_lem_1332 := h_step_hyp_60576.abs_le_of_zmod_lem w hB'
  have zmod_le_lem_104 := h_step_hyp_1282.abs_le_of_zmod_lem w hB'
  have h_eq_hyp_7604 := h_step_hyp_578.abs_le_lem_896 w h_step_hyp_60576 hB'
  have h_eq_hyp_530 := h_step_hyp_578.abs_le_lem_896 w h_step_hyp_1282 hB'
  have iBM := h_step_hyp_60576.abs_le_lem_896 w h_step_hyp_1282 hB'
  have xA := hζ.finrank_abs_zmod_eq_lem X hX
  have core_arithmetic_lt_lem_170 := hζ'.finrank_abs_zmod_eq_lem X hX
  have mM := h_step_hyp_7920.finrank_abs_zmod_eq_lem X hX
  have cont_mem_lem_4 := (log_le_of_zmod_lem_12 h_step_hyp_578 hB').trans h_log_le_hyp_628
  have matrix_linear_eq_of_cont_lem_18 := (log_le_of_zmod_lem_12 h_step_hyp_60576 hB').trans h_log_le_hyp_628
  have polynomialRingsDef_390 := (log_le_of_zmod_lem_12 h_step_hyp_1282 hB').trans h_log_le_hyp_628
  have I : ∀ {c d : ℕ → ℝ → ℝ≥0} (_ : w.ConvexMeasureNs1206 sc Q c) (_ : w.ConvexMeasureNs1206 sc Q d) (k : ℕ),
      Integrable (fun μ => (c k μ : ℝ) * d k μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun CoreArithmeticNs684 absDef_316 k => integrable_eq_of_measurable_lem_8 CoreArithmeticNs684.convex_measure_eq_lem_2594.1 absDef_316.convex_measure_eq_lem_2594.1 CoreArithmeticNs684.le_one absDef_316.le_one CoreArithmeticNs684.supp k
  have h_eq_hyp_9096 := convex_measure_eq_of_integrable_lem_22 (n := sc.n) (I h_step_hyp_578 h_step_hyp_578) (I h_step_hyp_578 h_step_hyp_60576)
  have h_eq_hyp_5140 := convex_measure_eq_of_integrable_lem_22 (n := sc.n) (I h_step_hyp_60576 h_step_hyp_578) (I h_step_hyp_60576 h_step_hyp_60576)
  have h_eq_hyp_1314 := convex_measure_eq_of_integrable_lem_22 (n := sc.n) (I h_step_hyp_1282 h_step_hyp_578) (I h_step_hyp_1282 h_step_hyp_60576)
  have h_eq_hyp_2306 := integrable_eq_lem_108 sc.n b a
  have h_eq_hyp_6588 := integrable_eq_lem_108 sc.n ((1 / 2 : ℝ≥0) • (a + b)) a
  have h_eq_hyp_9218 := integrable_eq_lem_108 sc.n ((1 / 2 : ℝ≥0) • (a + b)) b
  set F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B with hF
  set u := h_step_hyp_578.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) with hu
  set v := h_step_hyp_60576.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) with core_arithmetic_eq_lem_15176
  set z := h_step_hyp_1282.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) with hz
  set x := ζ.Y X with hx
  set y := ζ'.Y X with hy
  set polynomial_rings_eq_of_matrix_lem_166 := h_step_hyp_55514.Y X with matrix_eq_lem_588
  rw [h_step_hyp_8504] at xA core_arithmetic_lt_lem_170 mM
  have nu : norm_integral_eq_of_measurable_lem u ≤ 2 * S := hsq _ (convex_measure_eq_zero_lem_728 _) (by rw [abs_le] at norm_le_lem; linarith only [norm_le_lem.2, cont_mem_lem_4, h_le_hyp_11280, h_le_hyp_8806])
  have matrixDef_726 : norm_integral_eq_of_measurable_lem v ≤ 2 * S := hsq _ (convex_measure_eq_zero_lem_728 _) (by rw [abs_le] at matrix_linear_le_lem_1332; linarith only [matrix_linear_le_lem_1332.2, matrix_linear_eq_of_cont_lem_18, h_le_hyp_11280, h_le_hyp_8806])
  have nz : norm_integral_eq_of_measurable_lem z ≤ 2 * S := hsq _ (convex_measure_eq_zero_lem_728 _) (by rw [abs_le] at zmod_le_lem_104; linarith only [zmod_le_lem_104.2, polynomialRingsDef_390, h_le_hyp_11280, h_le_hyp_8806])
  have IsCombinatoricsGraphLePred60 : norm_integral_eq_of_measurable_lem x ≤ 2 * S := hsq _ (convex_measure_eq_zero_lem_728 _) (by rw [abs_le] at xA; linarith only [xA.2, cont_mem_lem_4, h_le_hyp_8806])
  have ny : norm_integral_eq_of_measurable_lem y ≤ 2 * S := hsq _ (convex_measure_eq_zero_lem_728 _) (by rw [abs_le] at core_arithmetic_lt_lem_170; linarith only [core_arithmetic_lt_lem_170.2, matrix_linear_eq_of_cont_lem_18, h_le_hyp_8806])
  have nm : norm_integral_eq_of_measurable_lem polynomial_rings_eq_of_matrix_lem_166 ≤ 2 * S := hsq _ (convex_measure_eq_zero_lem_728 _) (by rw [abs_le] at mM; linarith only [mM.2, polynomialRingsDef_390, h_le_hyp_8806])
  have h_step_hyp_52440 : norm_integral_eq_of_measurable_lem F ≤ 2 * S := hsq _ (convex_measure_eq_zero_lem_728 _) (by rw [hH]; linarith only [h_log_le_hyp_412])
  have hSt : t ^ 4 ≤ S * t ^ 4 := le_mul_of_one_le_left (by positivity) hS1
  have coreArithmeticDef_2316 : ∀ j c : w.A.M.F, ConvexMeasureConeNs2 X c → dist (j ⊞₂ F) (c ⊞₂ F) ≤ 1 / sc.T → norm_integral_eq_of_measurable_lem j ≤ 2 * S →
      norm_integral_eq_of_measurable_lem c ≤ 2 * S → |norm_integral_eq_of_measurable_lem j ^ 2 - norm_integral_eq_of_measurable_lem c ^ 2| ≤ 2 * t ^ 4 → |tensorLiouvilleDef_126 j F| ≤ 5 * S * t ^ 4 := by
    intro j c linear_recurrence_eq_zero_of_submodule_matrix_lem_4 d1 hj hc hq
    rw [h_step_hyp_8504] at d1
    have h := abs_le_lem_1202 j c F (h_step_hyp_36826 c linear_recurrence_eq_zero_of_submodule_matrix_lem_4)
    have s1 : norm_integral_eq_of_measurable_lem (j ⊞₂ F) + norm_integral_eq_of_measurable_lem (c ⊞₂ F) ≤ 8 * S := by
      have := artin_galois_le_lem_1096 j F; have := artin_galois_le_lem_1096 c F; linarith
    have p1 : dist (j ⊞₂ F) (c ⊞₂ F) * (norm_integral_eq_of_measurable_lem (j ⊞₂ F) + norm_integral_eq_of_measurable_lem (c ⊞₂ F)) ≤ t ^ 4 * (8 * S) :=
      mul_le_mul d1 s1 (add_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)) (by positivity)
    calc |tensorLiouvilleDef_126 j F| ≤ _ := h
      _ ≤ (t ^ 4 * (8 * S) + 2 * t ^ 4) / 2 := by gcongr
      _ ≤ 5 * S * t ^ 4 := by linarith only [hSt]
  have hα := coreArithmeticDef_2316 u x fx coreArithmeticDef_2748 nu IsCombinatoricsGraphLePred60 (by
    rw [abs_le] at norm_le_lem xA ⊢; constructor <;> linarith only [norm_le_lem.1, norm_le_lem.2, xA.1, xA.2, h_le_hyp_11280])
  have hβ := coreArithmeticDef_2316 v y polynomial_rings_eq_lem_7266 artinGaloisDef_92 matrixDef_726 ny (by
    rw [abs_le] at matrix_linear_le_lem_1332 core_arithmetic_lt_lem_170 ⊢; constructor <;> linarith only [matrix_linear_le_lem_1332.1, matrix_linear_le_lem_1332.2, core_arithmetic_lt_lem_170.1, core_arithmetic_lt_lem_170.2, h_le_hyp_11280])
  have hμ := coreArithmeticDef_2316 z polynomial_rings_eq_of_matrix_lem_166 polynomial_rings_iff_lem_218 matrixDef_390 nz nm (by
    rw [abs_le] at zmod_le_lem_104 mM ⊢; constructor <;> linarith only [zmod_le_lem_104.1, zmod_le_lem_104.2, mM.1, mM.2, h_le_hyp_11280])
  have hmid : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ 1600 * (sc.e * sc.T) := by
    have e1 : norm_integral_eq_of_measurable_lem ((2 : ℝ≥0) • z) ^ 2 = 4 * norm_integral_eq_of_measurable_lem z ^ 2 := by rw [convex_measure_eq_lem_6884]; push_cast; ring
    have e2 : tensorLiouvilleDef_126 (u ⊞₂ v) ((2 : ℝ≥0) • z) = 2 * tensorLiouvilleDef_126 z (u ⊞₂ v) := by
      rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500 (u ⊞₂ v) z]; push_cast; ring
    have ib := convex_measure_le_lem_3684 z u v
    have c1 := convex_measure_eq_lem_500 z u
    have c2 := convex_measure_eq_lem_500 z v
    have n1 := convex_measure_le_lem_3988 u v
    rw [abs_le_lem_16, e1, e2, n1]
    rw [abs_le] at norm_le_lem matrix_linear_le_lem_1332 zmod_le_lem_104 h_eq_hyp_7604 h_eq_hyp_530 iBM
    linarith only [norm_le_lem.1, norm_le_lem.2, matrix_linear_le_lem_1332.1, matrix_linear_le_lem_1332.2, zmod_le_lem_104.1, zmod_le_lem_104.2, h_eq_hyp_7604.1, h_eq_hyp_7604.2, h_eq_hyp_530.1, h_eq_hyp_530.2, iBM.1, iBM.2, ib, c1, c2,
      h_eq_hyp_9096, h_eq_hyp_5140, h_eq_hyp_1314, h_eq_hyp_2306, h_eq_hyp_6588, h_eq_hyp_9218]
  have h_step_hyp_39600 : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ≤ sc.T⁻¹ := by
    have h : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ sc.T⁻¹ ^ 2 := by rw [inv_pow]; linarith only [hmid, h_step_hyp_13440]
    exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 h_lt_hyp_1728.le) two_ne_zero).1 h
  have hγ : |tensorLiouvilleDef_126 (u ⊞₂ v) F - 2 * tensorLiouvilleDef_126 z F| ≤ 2 * S * t ^ 4 := by
    have h := abs_le_lem_896 F (u ⊞₂ v) ((2 : ℝ≥0) • z)
    rw [convex_measure_eq_lem_500 F (u ⊞₂ v), convex_measure_eq_lem_500 F ((2 : ℝ≥0) • z), convex_measure_eq_lem_1146] at h
    push_cast at h
    calc _ ≤ norm_integral_eq_of_measurable_lem F * dist (u ⊞₂ v) ((2 : ℝ≥0) • z) := h
      _ ≤ 2 * S * t ^ 4 := by rw [← matrix_linear_prop_lem_1010]; exact mul_le_mul h_step_hyp_52440 h_step_hyp_39600 dist_nonneg (by linarith)
  have prop_fld_1244 : tensorLiouvilleDef_126 (u ⊞₂ v) F - tensorLiouvilleDef_126 u F - tensorLiouvilleDef_126 v F ≤ 25 * S * t ^ 4 := by
    rw [abs_le] at hγ hα hβ hμ
    linarith only [hγ.1, hγ.2, hα.1, hβ.1, hμ.1, hμ.2]
  have h_sum_hyp_236 := abs_le_lem_1266 u v F nu matrixDef_726 h_step_hyp_52440 prop_fld_1244
  have h_step_hyp_8570 := abs_le_lem_1266 x y F IsCombinatoricsGraphLePred60 ny h_step_hyp_52440 (δ := 0) (by
    rw [h_step_hyp_36826 x fx, h_step_hyp_36826 y polynomial_rings_eq_lem_7266, h_step_hyp_36826 (x ⊞₂ y) (ConvexMeasureNs1908.convex_measure_eq_lem_178 fx polynomial_rings_eq_lem_7266)]; norm_num)
  simp only [mul_zero, Real.sqrt_zero, add_zero] at h_step_hyp_8570
  have detDef_12 : dist (y ⊞₂ F) (v ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← h_step_hyp_8504]; exact artinGaloisDef_92
  have dX : dist (x ⊞₂ F) (u ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← h_step_hyp_8504]; exact coreArithmeticDef_2748
  have t1 := abs_le_lem_896 (x ⊞₂ F) (y ⊞₂ F) (v ⊞₂ F)
  have t2 := abs_le_lem_896 (v ⊞₂ F) (x ⊞₂ F) (u ⊞₂ F)
  have prop_fld_2348 : norm_integral_eq_of_measurable_lem (x ⊞₂ F) ≤ 4 * S := by have := artin_galois_le_lem_1096 x F; linarith
  have h_ne_hyp_412 : norm_integral_eq_of_measurable_lem (v ⊞₂ F) ≤ 4 * S := by have := artin_galois_le_lem_1096 v F; linarith
  have p1 : norm_integral_eq_of_measurable_lem (x ⊞₂ F) * dist (y ⊞₂ F) (v ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul prop_fld_2348 detDef_12 dist_nonneg (by linarith)
  have p2 : norm_integral_eq_of_measurable_lem (v ⊞₂ F) * dist (x ⊞₂ F) (u ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul h_ne_hyp_412 dX dist_nonneg (by linarith)
  have c1 := convex_measure_eq_lem_500 (x ⊞₂ F) (v ⊞₂ F)
  have c2 := convex_measure_eq_lem_500 (v ⊞₂ F) (u ⊞₂ F)
  have r1 : √(2 * (25 * S * t ^ 4)) ≤ 8 * S * t ^ 2 := by
    rw [show 8 * S * t ^ 2 = √((8 * S * t ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_right h_le_hyp_11148 (by positivity : (0 : ℝ) ≤ t ^ 4), (by positivity : (0 : ℝ) ≤ S ^ 2 * t ^ 4)])
  have hA1 : S * t ^ 4 ≤ S ^ 2 * t ^ 2 := mul_le_mul h_le_hyp_11148 h_ne_hyp_304 (by positivity) (by positivity)
  have hA2 : S ^ 2 * t ^ 2 ≤ S ^ 2 * t := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_2624 (by positivity)
  have witt_subspace_eq_lem_336 : 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 16 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 2 * S)]
  have r2 : 25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 41 * S ^ 2 * t ^ 2 := by linarith only [witt_subspace_eq_lem_336, hA1]
  have matrix_linear_le_lem_238 : √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 10 * S * t := by
    rw [show 10 * S * t = √((10 * S * t) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [r2, sq_nonneg (S * t)])
  have core_arithmetic_exists_lem_182 : 3 * (2 * S) * √(2 * (25 * S * t ^ 4)) ≤ 48 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 6 * S)]
  have matrix_linear_ne_zero_lem_334 : 4 * (2 * S) * √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 80 * S ^ 2 * t := by
    linarith only [mul_le_mul_of_nonneg_left matrix_linear_le_lem_238 (by positivity : (0 : ℝ) ≤ 8 * S)]
  have fin : 25000 * (S ^ 2 * t) ≤ tendstoDef sc 2 ^ 2 := by
    have h_step_hyp_51338 : S ^ 2 * t = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) := by
      rw [Real.rpow_add h_lt_hyp_1728, Real.rpow_mul h_lt_hyp_1728.le, Real.rpow_two, h_step_hyp_43226, h_step_hyp_45322]
    have coreArithmeticDef_222 : tendstoDef sc 2 ^ 2 = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) * sc.T ^ (29 / 1125 : ℝ) := by
      unfold tendstoDef
      rw [← Real.rpow_add h_lt_hyp_1728, ← Real.rpow_two, ← Real.rpow_mul h_lt_hyp_1728.le]
      congr 1
      norm_num
    have h_step_hyp_53966 : S ≤ sc.T ^ (29 / 1125 : ℝ) := by
      rw [h_step_hyp_43226]; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    rw [coreArithmeticDef_222, ← h_step_hyp_51338]
    have h0 : 0 ≤ S ^ 2 * t := by positivity
    have h_le_hyp_6742 : (25000 : ℝ) ≤ S := le_trans (by norm_num) val_fld_2704
    linarith only [mul_le_mul_of_nonneg_left h_step_hyp_53966 h0, mul_le_mul_of_nonneg_left h_le_hyp_6742 h0]
  have hx0 := h_step_hyp_36826 x fx
  have hy0 := h_step_hyp_36826 y polynomial_rings_eq_lem_7266
  rw [abs_le] at h_sum_hyp_236 h_step_hyp_8570 h_eq_hyp_7604 hα hβ t1 t2 ⊢
  constructor <;> linarith only [h_sum_hyp_236.1, h_sum_hyp_236.2, h_step_hyp_8570.1, h_step_hyp_8570.2, h_eq_hyp_7604.1, h_eq_hyp_7604.2, hα.1, hα.2, hβ.1, hβ.2, t1.1, t1.2,
    t2.1, t2.2, c1, c2, p1, p2, hx0, hy0, h_le_hyp_11280, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, hA1, hA2, hSt, fin]

end ArtinDedekindLSeries.ConvexMeasureNs1482
