module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois76
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.QuantitativeCoreArithmeticLe
public import Proofs.ArtinGalois.ArtinGaloisNs3064SumLe1180
public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart10
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986.ArtinGaloisNs3168
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_760 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    F.B.integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem F.B ≤ E.Z ∧ (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V).integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) ≤ E.Z ^ 3 ∧
      dist (E.S.nu_2 F.polyMatrixProdDef) Chain2.o ≤ E.g.β * E.Z ^ 6 ∧ -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 F.B (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) := by
  obtain ⟨c₀, hc₀⟩ := artin_galois_le_lem_2974 (L := L)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have h_step_hyp_40588 : E.ConvexMeasureSitesNs2 c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.matrixDef_284 := (le_max_right _ _).trans hE.1
  have IsConvexMeasureExistsPred82 := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) IsConvexMeasureExistsPred82
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ val_fld_588 (le_max_right c₀ 3)).trans hE.2.1
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have h_le_hyp_15132 : ∀ n : ℕ, √(E.Z ^ (2 * n)) = E.Z ^ n := fun n => by
    rw [pow_mul', Real.sqrt_sq (pow_nonneg h_diff_hyp.le n)]
  have h_step_hyp_1534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V) := by
    let f : convexMeasureDef_696 E.w.D F.S.Ω × convexMeasureDef_696 E.w.D F.S.cardSumZmodDef × ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) →+ convexMeasureDef_696 E.w.D F.S.Ω × convexMeasureDef_696 E.w.D F.S.cardSumZmodDef :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact MatrixLinearNs1134.comp F.X.deriv_norm_eventually_lem (convex_measure_prop_of_surj_lem_8 f hf)
  have h_le_hyp_14208 : MatrixLinearNs1134 F.X.IsAbsLePred26 := (convex_measure_iff_lem_102.mp h_step_hyp_1534).1
  have hV : MatrixLinearNs1134 F.X.V := (convex_measure_iff_lem_102.mp h_step_hyp_1534).2.1
  have h_step_hyp_61424 : MatrixLinearNs1134 (F.X.X 0) := by
    have h := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → convexMeasureDef_696 E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → convexMeasureDef_696 E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) →+
        convexMeasureDef_696 E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => convexMeasureDef_696 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => convexMeasureDef_696 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => convexMeasureDef_696 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact MatrixLinearNs1134.comp h (convex_measure_prop_of_surj_lem_8 g hg)
  have hmem : (F.B, F.B) ∈ artinGaloisDef_328 E.ℛ E.g :=
    ⟨F.m, F.S.N 0, inferInstance, _, _, F.X.X 0, F.artin_galois_le_lem_3760.1, F.artin_galois_le_lem_3760.2.1, F.artin_galois_le_lem_3760.2.2.2.1,
      F.artin_galois_le_lem_3760.2.2.2.1, F.artin_galois_le_lem_3760.2.2.2.2, h_step_hyp_61424, rfl⟩
  have val_fld_3706 : F.B.integrable_integral_eq_of_tendsto_lem = 0 := (E.indep.size _ _ hmem).1.1
  have h_le_hyp_1628 : norm_integral_eq_of_measurable_lem F.B ≤ E.Z :=
    sq_le (convex_measure_eq_zero_lem_728 _) h_diff_hyp.le (hc₀ E h_step_hyp_40588 F.m (F.S.N 0) (E.convex_measure_ne_zero_lem_166 F.v) (F.X.X 0) F.artin_galois_le_lem_3760 h_step_hyp_61424)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.core_arithmetic_le_lem_6742
  have h_eq_hyp_7458 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_diff_hyp
  have h_log_le_hyp_682 : 0 ≤ Real.log E.Z := Real.log_nonneg val_fld_588
  have h_step_hyp_50254 : (F.S.cardSumZmodDef : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.cardSumZmodDef ≤ F.S.N 0 := by
      rw [Local2.CoreArithmeticNs3248.CoreArithmeticNs3722.core_arithmetic_eq_lem_10904]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
    have h2 : F.S.N 0 ≤ E.top :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
    exact_mod_cast h1.trans h2
  have h_log_card_le_hyp_14 : (Fintype.card E.w.D : ℝ) * Real.log F.S.cardSumZmodDef ≤ E.Z ^ 6 := by
    have h_lt_hyp_360 : (0 : ℝ) < F.S.cardSumZmodDef := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [SchemesCurvesNs564.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.cardSumZmodDef ≤ Real.log (E.top : ℝ) := Real.log_le_log h_lt_hyp_360 h_step_hyp_50254
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have h_le_hyp_7330 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.cardSumZmodDef
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil h_eq_hyp_7458 (mul_nonneg hD0 h_le_hyp_7330) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left h_log_card_le_hyp_24 (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ val_fld_588 (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have h_mem_hyp_500 : (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V).integrable_integral_eq_of_tendsto_lem = 0 := (E.w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 hV.1)).1
  have hVn : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) ≤ E.Z ^ 3 := by
    have h : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) ≤ √(E.Z ^ (2 * 3)) := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1748.core_arithmetic_le_of_zmod_lem_10 E.w hV id h_log_card_le_hyp_14
    rwa [h_le_hyp_15132] at h
  have val_fld_5042 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 2 ^ Fintype.card E.w.D := Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast le_trans (by norm_num) E.core_arithmetic_le_lem_6742) _
    have h3 : (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h3.trans (h2.trans E.pow_le)
  have h_step_hyp_61996 : (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z ^ (2 * 2) := by
    have h_step_hyp_14296 : (1 : ℝ) ≤ F.S.Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have h_le_hyp_11730 : (1 : ℝ) ≤ (E.Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have h_le_hyp_9124 : (F.S.Ω : ℝ) ≤ 2 * Real.exp (E.Z ^ 2) := le_trans (le_mul_of_one_le_right (by linarith) h_le_hyp_11730) F.exp_le_fld_12
    have diff_on_diff_exists_lem_8 : Real.log F.S.Ω ≤ E.Z ^ 2 + 1 := by
      have h := Real.log_le_log (by linarith) h_le_hyp_9124
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    have h_ne_zero_hyp_608 : 0 ≤ Real.log F.S.Ω := Real.log_nonneg h_step_hyp_14296
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z * (E.Z ^ 2 + 1) :=
          mul_le_mul val_fld_5042 diff_on_diff_exists_lem_8 h_ne_zero_hyp_608 h_diff_hyp.le
      _ ≤ E.Z ^ (2 * 2) := by
          have h3 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ val_fld_588 (by norm_num)
          have e : E.Z ^ (2 * 2) = E.Z * E.Z ^ 3 := by ring
          have e2 : E.Z * (E.Z ^ 2 + 1) = E.Z ^ 3 + E.Z := by ring
          rw [e, e2]
          nlinarith [mul_le_mul_of_nonneg_right IsConvexMeasureExistsPred82 (pow_nonneg h_diff_hyp.le 3)]
  have h_step_hyp_45158 : ∀ j, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26)) ≤ E.Z ^ 2 := fun j => by
    have h : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26)) ≤ √(E.Z ^ (2 * 2)) :=
      AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1748.core_arithmetic_le_of_zmod_lem_10 E.w h_le_hyp_14208
        (fun x => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ (j + 1)) (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)) h_step_hyp_61996
    rwa [h_le_hyp_15132] at h
  have h_le_hyp_11494 : 0 ≤ F.σ 0 := by
    have h := F.val_fld_1466 (Nat.zero_le F.r)
    rw [F.prop_fld_2094 F.r le_rfl] at h
    exact h
  have hPi : norm_integral_eq_of_measurable_lem (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26) ≤ F.σ 0 * E.Z ^ 2 := by
    unfold SchemesCurvesNs564.prodDef_2
    refine (AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs3064.sum_le_lem_1362 _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.prop_fld_2094 F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, norm_integral_eq_of_measurable_lem ((F.σ j - F.σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * E.Z ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.val_fld_1466 (Nat.le_succ j))
          rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (h_step_hyp_45158 j) hdj
      _ = F.σ 0 * E.Z ^ 2 := by rw [← Finset.sum_mul, hsum]
  have h_le_hyp_9238 : norm_integral_eq_of_measurable_lem F.polyMatrixProdDef ≤ E.g.β * E.Z ^ 6 := by
    have h1 : norm_integral_eq_of_measurable_lem F.polyMatrixProdDef ≤ norm_integral_eq_of_measurable_lem (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26) + norm_integral_eq_of_measurable_lem ((F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) :=
      PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308.convex_measure_le_lem_1508 (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26) ((F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, Real.coe_toNNReal _ h_le_hyp_11494] at h1
    have h_step_hyp_20204 := F.prop_fld_866 0
    have h_le_hyp_5378 : E.Z ^ 2 ≤ E.Z ^ 3 := pow_le_pow_right₀ val_fld_588 (by norm_num)
    have h2 : F.σ 0 * E.Z ^ 2 + F.σ 0 * E.Z ^ 3 ≤ 2 * (E.g.β * E.Z) * E.Z ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_5378 h_le_hyp_11494, mul_le_mul_of_nonneg_right h_step_hyp_20204 (pow_nonneg h_diff_hyp.le 3)]
    have h3 : 2 * (E.g.β * E.Z) * E.Z ^ 3 ≤ E.g.β * E.Z ^ 6 := by
      have e : 2 * (E.g.β * E.Z) * E.Z ^ 3 = E.g.β * (2 * E.Z ^ 4) := by ring
      have core_arithmetic_eq_lem_18972 : E.Z ^ 6 = E.Z ^ 4 * E.Z ^ 2 := by ring
      rw [e, core_arithmetic_eq_lem_18972]
      apply mul_le_mul_of_nonneg_left _ h_ne_zero_hyp_1696.le
      nlinarith [pow_pos h_diff_hyp 4]
    linarith [mul_le_mul_of_nonneg_left hVn h_le_hyp_11494]
  have hno : dist (E.S.norm_iff_lem.nu_2 F.polyMatrixProdDef) Chain2.o ≤ norm_integral_eq_of_measurable_lem F.polyMatrixProdDef := by
    have h1 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 F.polyMatrixProdDef 0).1
    rw [E.S.norm_iff_lem.convex_measure_mem_lem_26] at h1
    exact h1.trans (FilteredRingGrading.abs_le_lem_1176 E.S.norm_iff_lem.convex_measure_eq_lem_1214 _ _)
  have h_le_hyp_13082 : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg h_diff_hyp.le 3) hZT 2
  have val_fld_5230 : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    linarith
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hcR
  have h_step_hyp_36928 : ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨F.artin_galois_le_lem_3760.1, F.artin_galois_le_lem_3760.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, F.artin_galois_le_lem_3760.2.2.2.1⟩
  have hip : -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 F.B (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) :=
    ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_of_zmod_lem_148 E.ℛ hc1 h_step_hyp_36928 F.artin_galois_le_lem_3760.2.2.2.2 h_step_hyp_61424 hV.1 val_fld_5230
  exact ⟨val_fld_3706, h_le_hyp_1628, h_mem_hyp_500, hVn, hno.trans h_le_hyp_9238, hip⟩

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986.ArtinGaloisNs3168

end
