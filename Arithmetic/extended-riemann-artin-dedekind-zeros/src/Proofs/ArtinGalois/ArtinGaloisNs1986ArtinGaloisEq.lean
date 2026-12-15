module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois76
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGalois1838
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
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_1862 (E : SchemesCurvesNs564 L) (F : E.ArtinGaloisNs662) (o : towerBound) :
    E.w.artinGaloisDef_1058 1 (F.X.X 0) o = 1 * E.w.artinGaloisDef_1058 1 F.X.IsAbsLePred26 o + (F.S.Ω : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F.X.V o) := by
  have zmodDef_48 : ∀ c, (((F.X.X 0 o c).val : ℕ) : ℤ) =
      (F.S.Ω : ℤ) * ((F.X.V o c).val : ℤ) + ((F.X.IsAbsLePred26 o c).val : ℤ) := by
    intro c
    have h_le_hyp_14208 : (F.X.IsAbsLePred26 o c).val < F.S.Ω := ZMod.val_lt _
    have hV : (F.X.V o c).val < F.S.cardSumZmodDef := ZMod.val_lt _
    have hlt : F.S.Ω * (F.X.V o c).val + (F.X.IsAbsLePred26 o c).val < F.S.N 0 := by
      rw [Local2.CoreArithmeticNs3248.CoreArithmeticNs3722.core_arithmetic_eq_lem_10904]
      nlinarith
    have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.IsAbsLePred26 o c).val : ℕ) : ZMod (F.S.N 0)) := by
      simp [Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.X, Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.IsAbsEqZeroPred22, Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.T,
        Local2.CoreArithmeticNs3248.TensorLiouvilleStruct26]
    rw [hX, ZMod.val_natCast_of_lt hlt]
    push_cast
    ring
  show (∑ c, (((F.X.X 0 o c).val : ℕ) : ℤ) • E.w.matrix_linear_eq_of_mvpoly_poly_lem 1 c) =
    1 * (∑ c, (((F.X.IsAbsLePred26 o c).val : ℕ) : ℤ) • E.w.matrix_linear_eq_of_mvpoly_poly_lem 1 c) +
      (F.S.Ω : 𝓞 L) * ∑ c, (((F.X.V o c).val : ℕ) : ℤ) • E.w.matrix_linear_eq_of_mvpoly_poly_lem 1 c
  rw [one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [zmodDef_48 c]
  simp only [add_smul, mul_smul, zsmul_eq_mul, Int.cast_natCast]
  ring

theorem artin_galois_le_lem_630 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b (F.B ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (E.S.nu_2 F.polyMatrixProdDef) ≤
        E.S.b (F.IsCoreArithmeticPropPred2 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (E.S.nu_2 F.polyMatrixProdDef) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, k + 5, fun E hE F _ => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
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
  have h_step_hyp_33966 := F.artin_galois_le_lem_3760.2.2.2.2
  have h_eq_hyp_8454 := F.val_fld_4708.2.2.2.2
  have h_log_card_le_hyp_14 : (Fintype.card E.w.D : ℝ) * Real.log F.S.cardSumZmodDef ≤ E.sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h_step_hyp_33966.2
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
    rw [Local2.CoreArithmeticNs3248.CoreArithmeticNs3722.core_arithmetic_eq_lem_10904]
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
  have val_fld_5230 : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    nlinarith
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hcR
  have h_step_hyp_36928 : ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨F.artin_galois_le_lem_3760.1, F.artin_galois_le_lem_3760.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, F.artin_galois_le_lem_3760.2.2.2.1⟩
  have hpr : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (F.X.X 0) o ≠
      1 * E.w.artinGaloisDef_1058 1 F.X.IsAbsLePred26 o + (F.S.Ω : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F.X.V o)) ≤ E.sc.τ / 8 := by
    have h0 : (fun o => E.w.artinGaloisDef_1058 1 (F.X.X 0) o ≠
        1 * E.w.artinGaloisDef_1058 1 F.X.IsAbsLePred26 o + (F.S.Ω : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F.X.V o)) = fun _ => False :=
      funext fun o => by rw [artin_galois_eq_lem_1862 E F o]; simp
    rw [h0]
    have hp0 : card_abs_prod_le_lem (fun _ : towerBound => False) = 0 := by simp [card_abs_prod_le_lem]
    rw [hp0]
    exact div_nonneg E.sc.core_arithmetic_lt_lem_244.le (by norm_num)
  have hd : dist (F.B ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (F.IsCoreArithmeticPropPred2 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) ≤ E.sc.e * E.sc.T ^ 2 :=
    ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_of_abs_zmod_lem E.ℛ hc1 h_step_hyp_36928 h_eq_hyp_8454 h_step_hyp_33966 h_step_hyp_1534 h_step_hyp_61424 val_fld_5230 1 (Or.inl rfl)
      (fun v => (F.S.Ω : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) v) hpr
  have hvol : E.S.norm_iff_lem.convex_measure_eq_lem_7024 (E.S.norm_iff_lem.nu_2 F.polyMatrixProdDef) = 0 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 F.polyMatrixProdDef F.polyMatrixProdDef).2.1
  have hlip := (E.S.norm_iff_lem.abs_eq_zero_lem_218 (F.B ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (F.IsCoreArithmeticPropPred2 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V)).2.2.2.2
    (E.S.norm_iff_lem.nu_2 F.polyMatrixProdDef) Chain2.o hvol E.S.norm_iff_lem.convex_measure_eq_zero_lem_570
  rw [E.S.norm_iff_lem.convex_measure_eq_zero_lem_268, E.S.norm_iff_lem.convex_measure_eq_zero_lem_268, sub_self, sub_zero] at hlip
  have hno : dist (E.S.norm_iff_lem.nu_2 F.polyMatrixProdDef) Chain2.o ≤ norm_integral_eq_of_measurable_lem F.polyMatrixProdDef := by
    have h1 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 F.polyMatrixProdDef 0).1
    rw [E.S.norm_iff_lem.convex_measure_mem_lem_26] at h1
    exact h1.trans (FilteredRingGrading.abs_le_lem_1176 E.S.norm_iff_lem.convex_measure_eq_lem_1214 _ _)
  have h_mem_hyp_3636 := FilteredRingGrading.abs_le_lem_1176 E.S.norm_iff_lem.convex_measure_eq_lem_1214 (F.B ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (F.IsCoreArithmeticPropPred2 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V)
  have key : E.S.norm_iff_lem.b (F.B ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (E.S.norm_iff_lem.nu_2 F.polyMatrixProdDef) -
      E.S.norm_iff_lem.b (F.IsCoreArithmeticPropPred2 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (E.S.norm_iff_lem.nu_2 F.polyMatrixProdDef) ≤
      dist (F.B ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (F.IsCoreArithmeticPropPred2 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) * norm_integral_eq_of_measurable_lem F.polyMatrixProdDef :=
    (le_abs_self _).trans (hlip.trans (mul_le_mul h_mem_hyp_3636 hno dist_nonneg (dist_nonneg.trans h_mem_hyp_3636)))
  have h_le_hyp_11494 : 0 ≤ F.σ 0 := by
    have h := F.val_fld_1466 (Nat.zero_le F.r)
    rw [F.prop_fld_2094 F.r le_rfl] at h
    exact h
  have h_step_hyp_45158 : ∀ j, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26)) ≤ √E.sc.T := fun j =>
    AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1748.core_arithmetic_le_of_zmod_lem_10 E.w h_le_hyp_14208
      (fun x => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ (j + 1)) (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)) h_eq_hyp_8454.2
  have hPi : norm_integral_eq_of_measurable_lem (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26) ≤ F.σ 0 * √E.sc.T := by
    unfold SchemesCurvesNs564.prodDef_2
    refine (AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs3064.sum_le_lem_1362 _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.prop_fld_2094 F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, norm_integral_eq_of_measurable_lem ((F.σ j - F.σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * √E.sc.T := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.val_fld_1466 (Nat.le_succ j))
          rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (h_step_hyp_45158 j) hdj
      _ = F.σ 0 * √E.sc.T := by rw [← Finset.sum_mul, hsum]
  have hsq : √E.sc.T ≤ E.sc.T := by
    calc √E.sc.T ≤ √(E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq val_fld_2864.le
  have h_le_hyp_9238 : norm_integral_eq_of_measurable_lem F.polyMatrixProdDef ≤ 2 * (E.g.β * E.Z) * E.sc.T := by
    have hVn : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) ≤ √E.sc.T := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1748.core_arithmetic_le_of_zmod_lem_10 E.w hV id h_log_card_le_hyp_14
    have h1 : norm_integral_eq_of_measurable_lem F.polyMatrixProdDef ≤ norm_integral_eq_of_measurable_lem (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26) + norm_integral_eq_of_measurable_lem ((F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) :=
      PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308.convex_measure_le_lem_1508 (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26) ((F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, Real.coe_toNNReal _ h_le_hyp_11494] at h1
    have h_step_hyp_20204 := F.prop_fld_866 0
    have h_sum_hyp_338 := Real.sqrt_nonneg E.sc.T
    nlinarith [mul_le_mul_of_nonneg_left hVn h_le_hyp_11494, mul_le_mul_of_nonneg_right h_step_hyp_20204 h_sum_hyp_338,
      mul_le_mul_of_nonneg_left hsq (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)]
  have he : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
    le_trans E.exp_eventually_lem_18.1.1.1 (inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 hcR))
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ (k + 5) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right he (pow_nonneg val_fld_2864.le (k + 5))
    rwa [inv_mul_cancel₀ (pow_pos val_fld_2864 _).ne'] at h
  have he0 : 0 ≤ E.sc.e := E.sc.polynomial_rings_lt_lem_40.le
  have h_le_hyp_5686 : 0 < E.Z ^ k := pow_pos h_diff_hyp k
  have h_le_hyp_11464 : E.Z ^ k * E.Z ≤ E.sc.T := by
    calc E.Z ^ k * E.Z = E.Z ^ (k + 1) := (pow_succ _ _).symm
      _ ≤ E.Z ^ (k + 5) := pow_le_pow_right₀ val_fld_588 (by omega)
      _ ≤ E.sc.T := hZT
  have val_fld_5458 : 2 * E.sc.T ^ 4 ≤ E.sc.T ^ (k + 5) := by
    calc 2 * E.sc.T ^ 4 ≤ E.sc.T * E.sc.T ^ 4 := by nlinarith [pow_pos val_fld_2864 4, E.sc.artin_galois_le_lem_1846]
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ (k + 5) := pow_le_pow_right₀ val_fld_5822 (by omega)
  have mvpoly_poly_tot_deg_le_lem_206 : dist (F.B ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (F.IsCoreArithmeticPropPred2 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) * norm_integral_eq_of_measurable_lem F.polyMatrixProdDef ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    have h1 : dist (F.B ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (F.IsCoreArithmeticPropPred2 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) * norm_integral_eq_of_measurable_lem F.polyMatrixProdDef ≤
        (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) :=
      mul_le_mul hd h_le_hyp_9238 (convex_measure_eq_zero_lem_728 _) (mul_nonneg he0 (sq_nonneg _))
    have h3 : 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 1 := by
      calc 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 2 * E.sc.T ^ 3 * E.sc.e * E.sc.T :=
            mul_le_mul_of_nonneg_left h_le_hyp_11464 (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg val_fld_2864.le 3)) he0)
        _ = E.sc.e * (2 * E.sc.T ^ 4) := by ring
        _ ≤ E.sc.e * E.sc.T ^ (k + 5) := mul_le_mul_of_nonneg_left val_fld_5458 he0
        _ ≤ 1 := h_ideal_eq_hyp_18
    have h2 : (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k ≤ E.g.β := by
      calc (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k
          = E.g.β * (2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z)) := by ring
        _ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left h3 h_ne_zero_hyp_1696.le
        _ = E.g.β := mul_one _
    rw [← div_eq_mul_inv, le_div_iff₀ h_le_hyp_5686]
    exact (mul_le_mul_of_nonneg_right h1 h_le_hyp_5686.le).trans h2
  show E.S.norm_iff_lem.b (F.B ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (E.S.norm_iff_lem.nu_2 F.polyMatrixProdDef) ≤
    E.S.norm_iff_lem.b (F.IsCoreArithmeticPropPred2 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (E.S.norm_iff_lem.nu_2 F.polyMatrixProdDef) + E.g.β * (E.Z ^ k)⁻¹
  linarith [key, mvpoly_poly_tot_deg_le_lem_206]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986

end
