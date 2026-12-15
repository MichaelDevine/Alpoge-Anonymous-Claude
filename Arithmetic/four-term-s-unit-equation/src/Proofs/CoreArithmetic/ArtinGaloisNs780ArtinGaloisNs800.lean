import Proofs.SchemesCurves.ArtinGaloisNs780AbsSumNe
import Proofs.CoreArithmetic.CoreArithmeticNs104CoreArithmeticExistsPart2

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem ArtinGaloisNs800 : IsArtinGaloisLePred188 := by
  intro K F _ _ _ _ _ _ D a la h2 hR v j k k' m hm core_arithmetic_eq_lem_15176 hj hA hB h12 complex_analytic_lt_lem_12 v0
  haveI := hR.val_iff_lem_392
  obtain ⟨C, hx, hz, hp, hz', h_eq_hyp_6714⟩ := hR.val_iff_lem_12 h2
  rcases le_or_gt ‖v‖ m with hvm | hvm
  · refine ⟨0, core_arithmetic_lt_lem_306 ?_⟩
    rw [map_zero, zero_mul, zero_mul, sub_zero]
    exact ((hR.1.le 0 2).2.derivDef_100).trans ((one_le_div (norm_pos_iff.2 v0)).2 hvm)
  have hv1 := core_arithmetic_eq_lem_15176.le
  have hj1 : ‖j‖ ≤ 1 := hj.trans hv1
  have hT : ∀ (R : PolynomialRingsNs6 K (a 1)) x, R.ρ x (coeff_abs_eq_zero_lem K (a 1)) ≠ 0 := fun R x e =>
    R.core_arithmetic_mem_lem_348 x (by rw [e]; exact (R.G x).C.zero_mem)
  have hA' : polynomial_rings_eq_lem_2 ((C.z - 1) ^ 2 + IsNormNormLePred j hj1 * (C.z - 1) - (IsNormNormLePred v hv1 * (1 + coeff_abs_eq_zero_lem K (a 1))) ^ 2) <
      polynomial_rings_eq_lem_2 (IsNormNormLePred v hv1 : coreArithmeticDef_1030 K (a 1)) ^ 2 := by
    rw [norm_le_lem_290]
    have e : (((C.z - 1) ^ 2 + IsNormNormLePred j hj1 * (C.z - 1) - (IsNormNormLePred v hv1 * (1 + coeff_abs_eq_zero_lem K (a 1))) ^ 2 : coreArithmeticDef_1030 K (a 1)) : F) =
        sum_eq_lem_636 a ^ 2 + algebraMap K F j * sum_eq_lem_636 a - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [sum_eq_lem_636, ← hz]; push_cast [core_arithmetic_eq_of_norm_lem_22, core_arithmetic_le_lem_2084]; all_goals ring
    exact (congrArg (nu_2 K (a 1)) e).trans_lt (ArtinGaloisFramesNs.nu_2 h2 (pow_pos (norm_pos_iff.2 v0) 2) hA)
  have hB' : polynomial_rings_eq_lem_2 ((C.x - coeff_abs_eq_zero_lem K (a 1)) ^ 2 + IsNormNormLePred j hj1 * (C.x - coeff_abs_eq_zero_lem K (a 1)) * coeff_abs_eq_zero_lem K (a 1) -
      (IsNormNormLePred v hv1 * (1 + coeff_abs_eq_zero_lem K (a 1))) ^ 2) < polynomial_rings_eq_lem_2 (IsNormNormLePred v hv1 : coreArithmeticDef_1030 K (a 1)) ^ 2 := by
    rw [norm_le_lem_290]
    have e : (((C.x - coeff_abs_eq_zero_lem K (a 1)) ^ 2 + IsNormNormLePred j hj1 * (C.x - coeff_abs_eq_zero_lem K (a 1)) * coeff_abs_eq_zero_lem K (a 1) -
        (IsNormNormLePred v hv1 * (1 + coeff_abs_eq_zero_lem K (a 1))) ^ 2 : coreArithmeticDef_1030 K (a 1)) : F) =
        schemesCurvesDef_700 a ^ 2 + algebraMap K F j * schemesCurvesDef_700 a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [schemesCurvesDef_700, ← hx]; push_cast [core_arithmetic_eq_of_norm_lem_22, core_arithmetic_le_lem_2084]; all_goals ring
    exact (congrArg (nu_2 K (a 1)) e).trans_lt (ArtinGaloisFramesNs.nu_2 h2 (pow_pos (norm_pos_iff.2 v0) 2) hB)
  have core_arithmetic_exists_lem_718 : polynomial_rings_eq_lem_2 ((IsNormNormLePred v hv1 * (1 + coeff_abs_eq_zero_lem K (a 1))) ^ 2 : coreArithmeticDef_1030 K (a 1)) ≤ polynomial_rings_eq_lem_2 (IsNormNormLePred v hv1 : coreArithmeticDef_1030 K (a 1)) ^ 2 := by
    rw [abs_le_lem_1528]; exact pow_le_pow_left₀ (sum_exists_lem_68 _) (schemes_curves_le_lem_272 _ _) 2
  have h_ne_hyp_74 : polynomial_rings_eq_lem_2 (IsNormNormLePred j hj1 : coreArithmeticDef_1030 K (a 1)) ≤ polynomial_rings_eq_lem_2 (IsNormNormLePred v hv1 : coreArithmeticDef_1030 K (a 1)) := by rw [norm_le_lem_290, norm_le_lem_290]; exact hj
  have coreArithmeticDef_2286 : polynomial_rings_eq_lem_2 (C.z - 1) ≤ polynomial_rings_eq_lem_2 (IsNormNormLePred v hv1 : coreArithmeticDef_1030 K (a 1)) := core_arithmetic_le_lem_2610 h_ne_hyp_74 core_arithmetic_exists_lem_718 hA' (sum_exists_lem_68 _)
  have h_step_hyp_39812 : polynomial_rings_eq_lem_2 (C.x - coeff_abs_eq_zero_lem K (a 1)) ≤ polynomial_rings_eq_lem_2 (IsNormNormLePred v hv1 : coreArithmeticDef_1030 K (a 1)) :=
    core_arithmetic_le_lem_2610 (f := C.x - coeff_abs_eq_zero_lem K (a 1)) (c := IsNormNormLePred j hj1 * coeff_abs_eq_zero_lem K (a 1)) (w := (IsNormNormLePred v hv1 * (1 + coeff_abs_eq_zero_lem K (a 1))) ^ 2)
      ((schemes_curves_le_lem_272 _ _).trans h_ne_hyp_74) core_arithmetic_exists_lem_718 ((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt hB') (sum_exists_lem_68 _)
  have h_step_hyp_34566 : polynomial_rings_eq_lem_2 (IsNormNormLePred v hv1 : coreArithmeticDef_1030 K (a 1)) < 1 := by rw [norm_le_lem_290]; exact core_arithmetic_eq_lem_15176
  have matrix_linear_eq_lem_3452 : ∀ (R : PolynomialRingsNs6 K (a 1)) x, R.ρ x C.x = R.ρ x (coeff_abs_eq_zero_lem K (a 1)) := fun R x =>
    sub_eq_zero.1 (by rw [← map_sub]; exact R.z (h_step_hyp_39812.trans_lt h_step_hyp_34566) x)
  have h_step_hyp_32966 : ∀ (R : PolynomialRingsNs6 K (a 1)) x, R.ρ x C.z = 1 := fun R x => by
    have := R.z (coreArithmeticDef_2286.trans_lt h_step_hyp_34566) x
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  have h_step_hyp_48588 : polynomial_rings_eq_lem_2 (C.x * coeff_abs_eq_zero_lem K (a 1)) = 1 := by
    have := C.core_arithmetic_prop_of_tendsto_lem_2 (u := C.x * coeff_abs_eq_zero_lem K (a 1)) (g := 1) (fun R x => by
      rw [map_mul, matrix_linear_eq_lem_3452]; exact mul_ne_zero (hT R x) (hT R x))
    rwa [mul_one, schemes_curves_eq_zero_lem_50] at this
  have nz : polynomial_rings_eq_lem_2 C.z = 1 := by
    have := C.core_arithmetic_prop_of_tendsto_lem_2 (u := C.z) (g := 1) (fun R x => by rw [h_step_hyp_32966]; exact one_ne_zero)
    rwa [mul_one, schemes_curves_eq_zero_lem_50] at this
  have linear_recurrence_eq_lem_486 : ‖k‖ ≤ 1 := by
    have b : nu_2 K (a 1) (algebraMap K F k * (a 0 * a 1)) ≤ 1 := by
      have e : algebraMap K F k * (a 0 * a 1) =
          polynomialRingsDef_1072 D a la 0 1 - (polynomialRingsDef_1072 D a la 0 1 - algebraMap K F k * a 0 * a 1) := by ring
      rw [e]
      exact artin_galois_le_lem_2234 (hR.1.le 0 1).2.derivDef_100 ((h12.core_arithmetic_le_of_norm_lem_4 h2).trans (max_le (hvm.trans core_arithmetic_eq_lem_15176).le zero_le_one))
    rw [convex_measure_eq_lem_3856] at b
    have e2 : nu_2 K (a 1) (a 0 * a 1) = 1 := by rw [← hx]; exact h_step_hyp_48588
    rw [e2, mul_one] at b
    exact b
  have h_norm_le_hyp_40 : ‖k'‖ ≤ 1 := by
    have b : nu_2 K (a 1) (algebraMap K F k' * a 2) ≤ 1 := by
      have e : algebraMap K F k' * a 2 = polynomialRingsDef_1072 D a la 2 3 - (polynomialRingsDef_1072 D a la 2 3 - algebraMap K F k' * a 2) := by ring
      rw [e]
      exact artin_galois_le_lem_2234 (hR.1.le 2 3).2.derivDef_100 ((complex_analytic_lt_lem_12.core_arithmetic_le_of_norm_lem_4 h2).trans (max_le (hvm.trans core_arithmetic_eq_lem_15176).le zero_le_one))
    rw [convex_measure_eq_lem_3856] at b
    have e2 : nu_2 K (a 1) (a 2) = 1 := by rw [← hz]; exact nz
    rw [e2, mul_one] at b
    exact b
  have h_step_hyp_18104 : polynomial_rings_eq_lem_2 (coeff_abs_eq_zero_lem K (a 1) * C.x' - C.x * C.t' - IsNormNormLePred k linear_recurrence_eq_lem_486 * C.x * coeff_abs_eq_zero_lem K (a 1)) ≤ m := by
    have e : ((coeff_abs_eq_zero_lem K (a 1) * C.x' - C.x * C.t' - IsNormNormLePred k linear_recurrence_eq_lem_486 * C.x * coeff_abs_eq_zero_lem K (a 1) : coreArithmeticDef_1030 K (a 1)) : F) =
        polynomialRingsDef_1072 D a la 0 1 - algebraMap K F k * a 0 * a 1 := by
      rw [← h_eq_hyp_6714, ← hx]; push_cast [core_arithmetic_eq_of_norm_lem_22, core_arithmetic_le_lem_2084]; all_goals ring
    exact (congrArg (nu_2 K (a 1)) e).trans_le ((h12.core_arithmetic_le_of_norm_lem_4 h2).trans (max_le le_rfl hm.le))
  have h_step_hyp_54326 : polynomial_rings_eq_lem_2 (C.z' - IsNormNormLePred k' h_norm_le_hyp_40 * C.z) ≤ m := by
    have e : ((C.z' - IsNormNormLePred k' h_norm_le_hyp_40 * C.z : coreArithmeticDef_1030 K (a 1)) : F) = polynomialRingsDef_1072 D a la 2 3 - algebraMap K F k' * a 2 := by
      rw [← hz', ← hz]; push_cast [core_arithmetic_eq_of_norm_lem_22]; all_goals ring
    exact (congrArg (nu_2 K (a 1)) e).trans_le ((complex_analytic_lt_lem_12.core_arithmetic_le_of_norm_lem_4 h2).trans (max_le le_rfl hm.le))
  obtain ⟨γ, h_step_hyp_18350, hγ⟩ := C.core_arithmetic_exists_lem_826 (norm_le_lem_280 v hv1) (norm_le_lem_280 j hj1) (norm_le_lem_280 k linear_recurrence_eq_lem_486) (norm_le_lem_280 k' h_norm_le_hyp_40)
    (artin_galois_ne_zero_lem_640 (by rw [norm_le_lem_290]; exact norm_pos_iff.2 v0)) h_ne_hyp_74 hm.le hA' hB' h_step_hyp_18104 h_step_hyp_54326
  obtain ⟨h_det_ne_zero_hyp_26, h_le_hyp_8336⟩ := h_step_hyp_18350
  refine ⟨h_det_ne_zero_hyp_26 + k - k', core_arithmetic_lt_lem_306 ?_⟩
  rw [norm_le_lem_290] at hγ
  have e : ((C.p - (γ + IsNormNormLePred k linear_recurrence_eq_lem_486 - IsNormNormLePred k' h_norm_le_hyp_40) * C.x * C.z : coreArithmeticDef_1030 K (a 1)) : F) =
      polynomialRingsDef_1072 D a la 0 2 - algebraMap K F (h_det_ne_zero_hyp_26 + k - k') * a 0 * a 2 := by
    rw [← hp, ← hx, ← hz]; push_cast [core_arithmetic_eq_of_norm_lem_22, h_le_hyp_8336, map_add, map_sub]; all_goals ring
  rw [← e]
  exact hγ

end Arithmetic2.ArtinGaloisNs780
