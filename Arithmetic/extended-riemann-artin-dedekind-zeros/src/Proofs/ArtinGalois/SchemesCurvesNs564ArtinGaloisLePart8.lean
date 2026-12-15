module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart8
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart3
public import Proofs.ArtinGalois.SchemesCurvesNs564CoreArithmeticLePart2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart3
public import Proofs.ArtinGalois.SchemesCurvesNs564CoreArithmetic1216
public import Proofs.ArtinGalois.ArtinGaloisNs2194ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2634ArtinGaloisLe
public import Proofs.CoreArithmetic.ConvexMeasureIncNsCoreArithmeticLe
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs3072ArtinGaloisLe
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs2194.artin_galois_le_lem_1362 (E : SchemesCurvesNs564 L) : (E.A : ℝ) = E.g.β * E.Z := by
  unfold SchemesCurvesNs564.A
  exact Real.coe_toNNReal _ (mul_nonneg E.g.val_fld_5168.le (le_trans (by norm_num) E.prop_fld_1142))

theorem ArtinGaloisNs2194.core_arithmetic_le_lem_4212 (E : SchemesCurvesNs564 L) (k : ℕ) :
    (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos h_diff_hyp k)
  set core_arithmetic_eq_of_matrix_lem_184 : ℝ := E.Z⁻¹ with hzi
  have h_ne_zero_hyp_308 : 0 < core_arithmetic_eq_of_matrix_lem_184 := inv_pos.mpr h_diff_hyp
  have h_le_hyp_7194 : core_arithmetic_eq_of_matrix_lem_184 ≤ 1 / 100 := by
    rw [hzi]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have h_step_hyp_49046 : E.Z * core_arithmetic_eq_of_matrix_lem_184 = 1 := mul_inv_cancel₀ h_diff_hyp.ne'
  have hw : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * core_arithmetic_eq_of_matrix_lem_184 * core_arithmetic_eq_of_matrix_lem_184 := by
    rw [hzi, pow_add, mul_inv, pow_two, mul_inv]; ring
  rw [ArtinGaloisNs2194.artin_galois_le_lem_1362, hw]
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : core_arithmetic_eq_of_matrix_lem_184 + 2 * (core_arithmetic_eq_of_matrix_lem_184 * core_arithmetic_eq_of_matrix_lem_184) ≤ 1 := by nlinarith
  have hbe : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have h1 : E.g.β * E.Z * ((E.Z ^ k)⁻¹ * core_arithmetic_eq_of_matrix_lem_184 * core_arithmetic_eq_of_matrix_lem_184) = E.g.β * (E.Z ^ k)⁻¹ * core_arithmetic_eq_of_matrix_lem_184 := by
    linear_combination (E.g.β * (E.Z ^ k)⁻¹ * core_arithmetic_eq_of_matrix_lem_184) * h_step_hyp_49046
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left polynomial_rings_eq_of_mvpoly_poly_lem_560 hbe]

theorem ArtinGaloisNs2194.artin_galois_le_lem_1212 {K : Type} [Field K] {N : ConvexMeasureNs826.{0} K} {ξ α k ζ : N.F} {t : ℝ≥0} (ht : 1 ≤ t)
    {e R : ℝ} (he : 0 ≤ e) (hR : 0 ≤ R) (hd : dist ξ α ≤ norm_integral_eq_of_measurable_lem k) (hk : norm_integral_eq_of_measurable_lem k ^ 2 - e ≤ tensorLiouvilleDef_126 ξ k)
    (hα : tensorLiouvilleDef_126 α (ζ ⊞₂ t • k) ≤ (1 + t) * e + R * e) :
    tensorLiouvilleDef_126 ξ ζ ≤ tensorLiouvilleDef_126 k ζ + norm_integral_eq_of_measurable_lem ζ ^ 2 / (2 * t) + 2 * t * ((2 + R) * e) := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos ht
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine ArtinDedekindLSeries.ConvexMeasureIncNs.convex_measure_eq_of_prime_zmod_lem_30 matrix_linear_exists_lem_1318 hd ?_ ?_
  · nlinarith [mul_nonneg hR he]
  · have h := mul_nonneg (sub_nonneg.2 core_arithmetic_eq_lem_1284) (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + R) he)
    nlinarith

theorem ArtinGaloisNs2194.artin_galois_le_lem_1484 {D W : ℝ} (hD : 1 ≤ D) (hW : 1 ≤ W) :
    (D ^ 3 * W ^ 2)⁻¹ + D ^ 2 / (2 * (D ^ 2 * W)) + 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) ≤
      8 * W⁻¹ := by
  have hD0 : 0 < D := by linarith
  have h_prod_ne_zero_hyp_6 : 0 < W := by linarith
  have val_fld_3162 : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD
  have h1 : (D ^ 3 * W ^ 2)⁻¹ ≤ W⁻¹ := by
    apply inv_anti₀ h_prod_ne_zero_hyp_6
    nlinarith
  have h2 : D ^ 2 / (2 * (D ^ 2 * W)) = W⁻¹ / 2 := by
    field_simp
  have h3 : 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) = (4 / D + 2) * W⁻¹ := by
    field_simp
    ring
  have h4 : 4 / D ≤ 4 := div_le_self (by norm_num) hD
  have h_integrable_hyp_114 : 0 ≤ W⁻¹ := by positivity
  rw [h2, h3]
  nlinarith

theorem ArtinGaloisNs2194.matrix_linear_eq_of_lin_indep_nat_deg_lem_2 {Z : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (N k : ℕ) :
    Z ^ (2 * N + k + 6) = (Z ^ N) ^ 2 * Z ^ (k + 6) ∧ Z ^ (3 * N + 2 * k + 12) = (Z ^ N) ^ 3 * (Z ^ (k + 6)) ^ 2 ∧
      8 * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ ∧ Z * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ := by
  have h_diff_hyp : 0 < Z := by linarith
  have hW : Z ^ (k + 6) = Z ^ (k + 2) * Z ^ 4 := by rw [← pow_add]
  have hP : 0 < Z ^ (k + 2) := pow_pos h_diff_hyp _
  have h_step_hyp_1252 : 8 ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) IsConvexMeasureExistsPred82 4]
  have h_le_hyp_7052 : Z ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) IsConvexMeasureExistsPred82 3]
  refine ⟨by rw [← pow_mul, ← pow_add]; congr 1; ring, by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring, ?_, ?_⟩
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have h_dvd_hyp_98 : 8 * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h_step_hyp_1252
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h_dvd_hyp_98 hi.le]
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have h4 : Z * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h_le_hyp_7052
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h4 hi.le]

set_option maxHeartbeats 800000 in
theorem artin_galois_le_lem_3212 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, (E.A : ℝ) * F.artinGaloisDef_302 - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (F.coreArithmeticDef_926 j) (F.artinGaloisDef_1474 j) - E.S.b F.CoreArithmeticNs782 (F.artinGaloisDef_1474 j) := by
  intro κ k
  obtain ⟨κ', cN, h_step_hyp_3060⟩ := ArtinGaloisNs2194.artin_galois_eq_zero_lem_512 (L := L) κ
  obtain ⟨h_step_hyp_55844, h_le_hyp_8244⟩ := artin_galois_eq_zero_lem_204 (L := L) κ
  obtain ⟨h_step_hyp_56946, h_le_hyp_9864⟩ := artin_galois_exists_lem_694 (L := L)
  obtain ⟨h_step_hyp_61714, h_step_hyp_23190⟩ := artin_galois_le_lem_2484 (L := L)
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := ArtinGaloisNs2194.artin_galois_le_lem_2948 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_hyp_12236, h_le_hyp_15198⟩ := artin_galois_le_lem_3712 hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_hyp_45720, h_mem_hyp_3946⟩ := artin_galois_le_lem_280 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_hyp_35286, hSt⟩ := artin_galois_le_lem_1714 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_le_hyp_6934, hU⟩ := artin_galois_eq_zero_lem_562 (L := L) (κ + 1) (k + 2)
  refine ⟨cN + h_step_hyp_55844 + h_step_hyp_56946 + h_step_hyp_61714 + mvpoly_poly_eq_lem_1628 + h_step_hyp_12236 + h_step_hyp_45720 + h_step_hyp_35286 + h_le_hyp_6934, fun E hE F hM j => ?_⟩
  have h_step_hyp_2238 : ∀ c', c' ≤ cN + h_step_hyp_55844 + h_step_hyp_56946 + h_step_hyp_61714 + mvpoly_poly_eq_lem_1628 + h_step_hyp_12236 + h_step_hyp_45720 + h_step_hyp_35286 + h_le_hyp_6934 → E.ConvexMeasureSitesNs2 c' := fun _ h => hE.mono h
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨h_le_hyp_2962, hpow2, h_step_hyp_26670, val_fld_454⟩ := ArtinGaloisNs2194.matrix_linear_eq_of_lin_indep_nat_deg_lem_2 IsConvexMeasureExistsPred82 N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, -, hnp, -⟩ := h_step_hyp_3060 E (h_step_hyp_2238 cN (by omega)) F hM
  obtain ⟨h_step_hyp_22070, -, -, -⟩ := h_step_hyp_23190 E (h_step_hyp_2238 h_step_hyp_61714 (by omega)) F
  have h_step_hyp_11676 : E.ArtinGaloisNs1154 F.m F.mvpolyPolyDef_720 F.q := h_step_hyp_22070 F.mvpolyPolyDef_720 (by simp) F.q (by simp)
  have artin_galois_exists_lem_314 : E.ArtinGaloisNs1154 F.m F.s F.q := h_step_hyp_22070 F.s (by simp) F.q (by simp)
  obtain ⟨-, -, -, h_step_hyp_38324, -⟩ := h_step_hyp_11676
  obtain ⟨-, -, -, h_step_hyp_44168, -⟩ := artin_galois_exists_lem_314
  have hC := h_le_hyp_8244 E (h_step_hyp_2238 h_step_hyp_55844 (by omega)) F hM 1 le_rfl
  rw [F.artin_galois_eq_lem_10104] at hC
  obtain ⟨-, val_fld_5594, prop_fld_2238⟩ := hC
  have hs1 : (Pi.single j (1 : ℝ≥0) : Fin F.M → ℝ≥0) ≤ 1 := by
    intro i; simp only [Pi.one_apply, Pi.single_apply]; split_ifs <;> simp
  have h_eq_hyp_9468 := h_le_hyp_8244 E (h_step_hyp_2238 h_step_hyp_55844 (by omega)) F hM (Pi.single j 1) hs1
  rw [F.artin_galois_eq_lem_7368 j] at h_eq_hyp_9468
  obtain ⟨-, h_eq_hyp_658, -⟩ := h_eq_hyp_9468
  have h_step_hyp_3054 : norm_integral_eq_of_measurable_lem (F.coreArithmeticDef_926 j) = F.combinatoricsGraphDef_36 := h_le_hyp_9864 E (h_step_hyp_2238 h_step_hyp_56946 (by omega)) F j
  obtain ⟨h_step_hyp_17842, -⟩ := hP E (h_step_hyp_2238 mvpoly_poly_eq_lem_1628 (by omega)) F hM
  have h_eq_hyp_8036 := h_step_hyp_17842 j
  have hu0 : (F.p ⊞₂ F.coreArithmeticDef_926 j).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hp0, h_eq_hyp_658, add_zero]
  have hpi := h_mem_hyp_3946 E (h_step_hyp_2238 h_step_hyp_45720 (by omega)) F hM j
  obtain ⟨tt, h_ne_hyp_304⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have h_le_hyp_13492 : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, h_ne_hyp_304]; exact one_le_pow₀ val_fld_588
  have h_lt_hyp_1186 : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ val_fld_588 (by omega))
  have hpb := h_le_hyp_15198 E (h_step_hyp_2238 h_step_hyp_12236 (by omega)) F h_lt_hyp_1186 j tt h_le_hyp_13492 h_ne_hyp_304.le
  have hwt : (fun i : Fin F.M => if i = j then (1 : ℝ≥0) else (1 + tt)⁻¹) ≤ 1 := by
    intro i
    simp only [Pi.one_apply]
    split_ifs
    · exact le_rfl
    · exact inv_le_one_of_one_le₀ le_self_add
  have hst := hSt E (h_step_hyp_2238 h_step_hyp_35286 (by omega)) F hM F.mvpolyPolyDef_720 F.s _ h_step_hyp_38324 h_step_hyp_44168 (artin_galois_le_lem_1318 F).2.1 (fun _ _ _ => le_rfl) hwt
  have hst' : tensorLiouvilleDef_126 (E.S.zmodZmodDef F.p) (E.S.zmodZmodDef (F.CoreArithmeticNs1612 fun i => if i = j then 1 else (1 + tt)⁻¹)) ≤
      (E.Z ^ (3 * N + 2 * k + 12))⁻¹ := hst
  have hx : F.artinGaloisDef_1474 j = E.S.nu_2 (E.A • (F.p ⊞₂ F.coreArithmeticDef_926 j)) := rfl
  have h2 := hU E (h_step_hyp_2238 h_le_hyp_6934 (by omega)) F.C (F.p ⊞₂ F.coreArithmeticDef_926 j) val_fld_5594 hu0 prop_fld_2238
  rw [← hx] at h2
  have hb : tensorLiouvilleDef_126 (F.coreArithmeticDef_926 j).matrix_linear_eq_lem_3254 (E.A • (F.p ⊞₂ F.coreArithmeticDef_926 j)).matrix_linear_eq_lem_3254 ≤ E.S.b (F.coreArithmeticDef_926 j) (F.artinGaloisDef_1474 j) :=
    (E.S.norm_iff_lem.convex_measure_eq_zero_lem_526 _ _).1
  rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_eq_hyp_658, FilteredRingGrading.abs_eq_lem_792, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hu0, convex_measure_eq_lem_5064] at hb
  have prod_prop_lem := convex_measure_le_lem_3684 (F.coreArithmeticDef_926 j) F.p (F.coreArithmeticDef_926 j)
  rw [convex_measure_eq_zero_lem_266, h_step_hyp_3054] at prod_prop_lem
  have h_step_hyp_47124 : E.S.b F.CoreArithmeticNs782 (F.artinGaloisDef_1474 j) = (F.M : ℝ)⁻¹ * E.S.b F.C (F.artinGaloisDef_1474 j) := by
    have h := E.S.norm_iff_lem.convex_measure_eq_lem_1024 ((F.M : ℝ≥0)⁻¹) 0 F.C (F.artinGaloisDef_1474 j)
    rw [FilteredRingGrading.convex_measure_eq_lem_2798] at h
    simpa [ArtinGaloisNs3050.CoreArithmeticNs782] using h
  have hd : dist (E.S.zmodZmodDef (F.p ⊞₂ F.coreArithmeticDef_926 j)) (E.S.zmodZmodDef F.p) ≤ norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) := by
    calc _ ≤ dist (F.p ⊞₂ F.coreArithmeticDef_926 j) F.p := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S _ _
      _ = norm_integral_eq_of_measurable_lem (F.coreArithmeticDef_926 j) := by rw [dist_comm, convex_measure_le_lem_3588]
      _ = _ := (ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S _).symm
  have h_le_hyp_916 := ArtinGaloisNs3072.artin_galois_le_lem_200 E.S (F.coreArithmeticDef_926 j) F.p
  rw [convex_measure_eq_lem_5090 (F.coreArithmeticDef_926 j) F.p] at h_le_hyp_916
  have h_le_hyp_10644 : norm_integral_eq_of_measurable_lem F.C ≤ E.Z ^ N := prop_fld_2238.trans (pow_le_pow_right₀ val_fld_588 (by omega))
  have h_le_hyp_12692 : norm_integral_eq_of_measurable_lem F.p ≤ E.Z ^ N := hnp.trans (pow_le_pow_right₀ val_fld_588 (by omega))
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ val_fld_588
  have val_fld_3716 : (1 : ℝ) ≤ W := one_le_pow₀ val_fld_588
  have val_fld_3162 : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD1
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have h_step_hyp_45142 : e ≤ W⁻¹ := by
    rw [heq]
    exact inv_anti₀ (by positivity)
      ((le_self_pow₀ val_fld_3716 (by norm_num : (2 : ℕ) ≠ 0)).trans (le_mul_of_one_le_left (by positivity) val_fld_3162))
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have h_ne_zero_hyp_1696 : 0 ≤ E.g.β := E.g.val_fld_5168.le
  have hk : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) ^ 2 - e ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef (F.p ⊞₂ F.coreArithmeticDef_926 j)) (E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) := by
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S]
    linarith
  have hα : tensorLiouvilleDef_126 (E.S.zmodZmodDef F.p) (E.S.zmodZmodDef F.C ⊞₂ tt • E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) ≤ (1 + tt) * e + D * e := by
    have h1 := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_le_lem_66 (E.S.zmodZmodDef F.p) (E.S.zmodZmodDef F.C ⊞₂ tt • E.S.zmodZmodDef (F.coreArithmeticDef_926 j))
      ((1 + tt) • E.S.zmodZmodDef (F.CoreArithmeticNs1612 fun i => if i = j then 1 else (1 + tt)⁻¹))
    rw [convex_measure_eq_lem_5064] at h1
    have h_step_hyp_28642 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef F.p) ≤ D := by rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S]; exact h_le_hyp_12692
    have h3 := mul_le_mul h_step_hyp_28642 hpb dist_nonneg (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := ArtinGaloisNs2194.artin_galois_le_lem_1212 (ξ := E.S.zmodZmodDef (F.p ⊞₂ F.coreArithmeticDef_926 j)) (α := E.S.zmodZmodDef F.p)
    (k := E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) (ζ := E.S.zmodZmodDef F.C) h_le_hyp_13492 he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [h_ne_hyp_304, h_le_hyp_2962] at hcone
  have h_step_hyp_43212 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef F.C) ^ 2 ≤ D ^ 2 := by
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S]
    exact pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h_le_hyp_10644 2
  have hq : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef F.C) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right h_step_hyp_43212 (by positivity)
  have h_eq_hyp_984 := ArtinGaloisNs2194.artin_galois_le_lem_1484 hD1 val_fld_3716
  rw [← heq] at h_eq_hyp_984
  have h_step_hyp_50034 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) (E.S.zmodZmodDef F.C) ≤ F.combinatoricsGraphDef_36 ^ 2 + e := by rw [convex_measure_eq_lem_500]; exact hpi
  have hI : tensorLiouvilleDef_126 (E.S.zmodZmodDef F.C) (E.S.zmodZmodDef (F.p ⊞₂ F.coreArithmeticDef_926 j)) ≤ F.combinatoricsGraphDef_36 ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [convex_measure_eq_lem_500]
    linarith
  have h_step_hyp_12108 : (E.A : ℝ) * e ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    rw [ArtinGaloisNs2194.artin_galois_le_lem_1362]
    have h1 : E.Z * e ≤ E.Z * W⁻¹ := mul_le_mul_of_nonneg_left h_step_hyp_45142 h_diff_hyp.le
    have := mul_le_mul_of_nonneg_left (h1.trans val_fld_454) h_ne_zero_hyp_1696
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (E.A : ℝ) * F.combinatoricsGraphDef_36 ^ 2 - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤ E.S.b (F.coreArithmeticDef_926 j) (F.artinGaloisDef_1474 j) := by
    have := mul_le_mul_of_nonneg_left (show F.combinatoricsGraphDef_36 ^ 2 - e ≤ tensorLiouvilleDef_126 (F.coreArithmeticDef_926 j) (F.p ⊞₂ F.coreArithmeticDef_926 j) by linarith) ha0
    linarith
  have h_sum_hyp_8 := ArtinGaloisNs2194.core_arithmetic_le_lem_4212 E k
  rw [h_step_hyp_47124]
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.convex_measure_le_lem_1730
  have h_lt_hyp_1330 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
  have h_le_hyp_6914 : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have h_eq_hyp_3788 : E.S.b F.C (F.artinGaloisDef_1474 j) ≤ (E.A : ℝ) * F.combinatoricsGraphDef_36 ^ 2 + ((E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have := mul_le_mul_of_nonneg_left hI ha0
    linarith
  have hMb := mul_le_mul_of_nonneg_left h_eq_hyp_3788 h_lt_hyp_1330
  have hM2 := mul_le_mul_of_nonneg_right h_le_hyp_6914
    (show 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹ by positivity)
  have hρ : (E.A : ℝ) * F.artinGaloisDef_302 = (E.A : ℝ) * F.combinatoricsGraphDef_36 ^ 2 - (F.M : ℝ)⁻¹ * ((E.A : ℝ) * F.combinatoricsGraphDef_36 ^ 2) := by
    simp only [ArtinGaloisNs3050.artinGaloisDef_302]; ring
  rw [hρ]
  linarith

set_option maxHeartbeats 800000 in
theorem artin_galois_le_lem_214 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.artinGaloisDef_1116 F.x' ≤ (E.A : ℝ) * norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ^ 2 + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨κ', cN, h_step_hyp_3060⟩ := ArtinGaloisNs2194.artin_galois_eq_zero_lem_512 (L := L) κ
  obtain ⟨h_step_hyp_55844, h_le_hyp_8244⟩ := artin_galois_eq_zero_lem_204 (L := L) κ
  obtain ⟨h_step_hyp_61714, h_step_hyp_23190⟩ := artin_galois_le_lem_2484 (L := L)
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := ArtinGaloisNs2194.artin_galois_le_lem_2948 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_hyp_47544, h_step_hyp_480⟩ := artin_galois_le_lem_2460 hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_hyp_35286, hSt⟩ := artin_galois_le_lem_1714 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_hyp_1016, h_step_hyp_49020⟩ := artin_galois_le_lem_3456 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_le_hyp_6934, hU⟩ := artin_galois_eq_zero_lem_562 (L := L) κ' (k + 2)
  refine ⟨cN + h_step_hyp_55844 + h_step_hyp_61714 + mvpoly_poly_eq_lem_1628 + h_step_hyp_47544 + h_step_hyp_35286 + h_step_hyp_1016 + h_le_hyp_6934, fun E hE F hM => ?_⟩
  have h_step_hyp_2238 : ∀ c', c' ≤ cN + h_step_hyp_55844 + h_step_hyp_61714 + mvpoly_poly_eq_lem_1628 + h_step_hyp_47544 + h_step_hyp_35286 + h_step_hyp_1016 + h_le_hyp_6934 → E.ConvexMeasureSitesNs2 c' := fun _ h => hE.mono h
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨h_le_hyp_2962, hpow2, h_step_hyp_26670, val_fld_454⟩ := ArtinGaloisNs2194.matrix_linear_eq_of_lin_indep_nat_deg_lem_2 IsConvexMeasureExistsPred82 N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, h_step_hyp_17596, hnp, h_step_hyp_52418⟩ := h_step_hyp_3060 E (h_step_hyp_2238 cN (by omega)) F hM
  obtain ⟨h_step_hyp_22070, -, -, -⟩ := h_step_hyp_23190 E (h_step_hyp_2238 h_step_hyp_61714 (by omega)) F
  have h_step_hyp_11676 : E.ArtinGaloisNs1154 F.m F.mvpolyPolyDef_720 F.q := h_step_hyp_22070 F.mvpolyPolyDef_720 (by simp) F.q (by simp)
  obtain ⟨-, -, -, h_step_hyp_38324, -⟩ := h_step_hyp_11676
  have h_lt_hyp_1256 : (fun _ : Fin F.M => (F.M : ℝ≥0)⁻¹) ≤ 1 := fun _ =>
    inv_le_one_of_one_le₀ (by exact_mod_cast F.convex_measure_le_lem_1730)
  have prop_fld_2190 := h_le_hyp_8244 E (h_step_hyp_2238 h_step_hyp_55844 (by omega)) F hM _ h_lt_hyp_1256
  rw [F.artin_galois_eq_lem_3200] at prop_fld_2190
  obtain ⟨-, h_le_hyp_8794, h_step_hyp_42374⟩ := prop_fld_2190
  obtain ⟨-, h_step_hyp_21788⟩ := hP E (h_step_hyp_2238 mvpoly_poly_eq_lem_1628 (by omega)) F hM
  have hu0 : (F.p ⊞₂ F.CoreArithmeticNs782).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hp0, h_le_hyp_8794, add_zero]
  have hpy := (h_step_hyp_49020 E (h_step_hyp_2238 h_step_hyp_1016 (by omega)) F hM).1
  obtain ⟨tt, h_ne_hyp_304⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have h_le_hyp_13492 : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, h_ne_hyp_304]; exact one_le_pow₀ val_fld_588
  have h_lt_hyp_1186 : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ val_fld_588 (by omega))
  obtain ⟨h_step_hyp_62116, h_step_hyp_3798, h_step_hyp_33990⟩ := h_step_hyp_480 E (h_step_hyp_2238 h_step_hyp_47544 (by omega)) F h_lt_hyp_1186 tt h_le_hyp_13492 h_ne_hyp_304.le
  have hu1 : tt / (1 + tt) ≤ 1 := by rw [div_le_one (by positivity)]; exact le_add_self
  have h_step_hyp_43342 : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m ((tt / (1 + tt)) • F.mvpolyPolyDef_720) := matrix_linear_eq_lem_1930 h_step_hyp_38324 hu1
  have hUS : ∀ τ j μ, ((tt / (1 + tt)) • F.mvpolyPolyDef_720) τ j μ ≤ F.s τ j μ := by
    intro τ j μ
    have h1 := (artin_galois_le_lem_1318 F).2.1 τ j μ
    calc ((tt / (1 + tt)) • F.mvpolyPolyDef_720) τ j μ = (tt / (1 + tt)) * F.mvpolyPolyDef_720 τ j μ := rfl
      _ ≤ 1 * F.mvpolyPolyDef_720 τ j μ := mul_le_mul_of_nonneg_right hu1 zero_le
      _ = F.mvpolyPolyDef_720 τ j μ := one_mul _
      _ ≤ F.s τ j μ := h1
  have hst := hSt E (h_step_hyp_2238 h_step_hyp_35286 (by omega)) F hM _ _ _ h_step_hyp_43342 h_step_hyp_3798 hUS h_step_hyp_33990 h_lt_hyp_1256
  rw [F.artin_galois_eq_lem_3200] at hst
  have hx : F.x' = E.S.nu_2 (E.A • (F.p ⊞₂ F.CoreArithmeticNs782)) := rfl
  have h2 := hU E (h_step_hyp_2238 h_le_hyp_6934 (by omega)) F.artinGaloisDef_1116 (F.p ⊞₂ F.CoreArithmeticNs782) h_step_hyp_17596 hu0 h_step_hyp_52418
  rw [← hx] at h2
  have hd : dist (E.S.zmodZmodDef (F.p ⊞₂ F.CoreArithmeticNs782)) (E.S.zmodZmodDef F.CoreArithmeticNs782) ≤ norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef F.p) := by
    calc _ ≤ dist (F.p ⊞₂ F.CoreArithmeticNs782) F.CoreArithmeticNs782 := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S _ _
      _ = norm_integral_eq_of_measurable_lem F.p := by rw [convex_measure_eq_lem_5090, dist_comm, convex_measure_le_lem_3588]
      _ = _ := (ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S _).symm
  have h_le_hyp_916 := ArtinGaloisNs3072.artin_galois_le_lem_200 E.S F.p F.CoreArithmeticNs782
  have h_le_hyp_10252 : norm_integral_eq_of_measurable_lem F.CoreArithmeticNs782 ≤ E.Z ^ N := h_step_hyp_42374.trans (pow_le_pow_right₀ val_fld_588 (by omega))
  have h_le_hyp_11610 : norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ≤ E.Z ^ N := h_step_hyp_52418.trans (pow_le_pow_right₀ val_fld_588 (by omega))
  set MX := E.ℛ.matrix_linear_exists_lem_470 ((tt / (1 + tt)) • F.mvpolyPolyDef_720) F.q F.X ⊞₂
    core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 (F.coreArithmeticDef_1216 (tt / (1 + tt))) F.q₁ (F.CombinatoricsGraphNs270 k) with val_fld_5182
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ val_fld_588
  have val_fld_3716 : (1 : ℝ) ≤ W := one_le_pow₀ val_fld_588
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have h_ne_zero_hyp_1696 : 0 ≤ E.g.β := E.g.val_fld_5168.le
  have hk : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef F.p) ^ 2 - e ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef (F.p ⊞₂ F.CoreArithmeticNs782)) (E.S.zmodZmodDef F.p) := by
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S]
    linarith
  have hα : tensorLiouvilleDef_126 (E.S.zmodZmodDef F.CoreArithmeticNs782) (E.S.zmodZmodDef F.artinGaloisDef_1116 ⊞₂ tt • E.S.zmodZmodDef F.p) ≤ (1 + tt) * e + D * e := by
    have h1 := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_le_lem_66 (E.S.zmodZmodDef F.CoreArithmeticNs782) (E.S.zmodZmodDef F.artinGaloisDef_1116 ⊞₂ tt • E.S.zmodZmodDef F.p) ((1 + tt) • E.S.zmodZmodDef MX)
    rw [convex_measure_eq_lem_5064] at h1
    have h_step_hyp_14948 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef F.CoreArithmeticNs782) ≤ D := by rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S]; exact h_le_hyp_10252
    have h3 := mul_le_mul h_step_hyp_14948 h_step_hyp_62116 dist_nonneg (by positivity)
    have hst' : tensorLiouvilleDef_126 (E.S.zmodZmodDef F.CoreArithmeticNs782) (E.S.zmodZmodDef MX) ≤ e := by rw [convex_measure_eq_lem_500]; exact hst
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := ArtinGaloisNs2194.artin_galois_le_lem_1212 (ξ := E.S.zmodZmodDef (F.p ⊞₂ F.CoreArithmeticNs782)) (α := E.S.zmodZmodDef F.CoreArithmeticNs782)
    (k := E.S.zmodZmodDef F.p) (ζ := E.S.zmodZmodDef F.artinGaloisDef_1116) h_le_hyp_13492 he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [h_ne_hyp_304, h_le_hyp_2962] at hcone
  have h_le_hyp_15308 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef F.artinGaloisDef_1116) ^ 2 ≤ D ^ 2 := by
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S]
    exact pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h_le_hyp_11610 2
  have hq : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef F.artinGaloisDef_1116) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right h_le_hyp_15308 (by positivity)
  have h_eq_hyp_984 := ArtinGaloisNs2194.artin_galois_le_lem_1484 hD1 val_fld_3716
  rw [← heq] at h_eq_hyp_984
  have hI : tensorLiouvilleDef_126 (E.S.zmodZmodDef F.artinGaloisDef_1116) (E.S.zmodZmodDef (F.p ⊞₂ F.CoreArithmeticNs782)) ≤ norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [convex_measure_eq_lem_500]
    linarith
  have h_sum_hyp_8 := ArtinGaloisNs2194.core_arithmetic_le_lem_4212 E k
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have hAI := mul_le_mul_of_nonneg_left hI ha0
  have h_eq_hyp_822 : 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ := by positivity
  have h_mem_hyp_2432 : 0 ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by positivity
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
