import Proofs.CoreArithmetic.ArtinGaloisNs780ModuleUnit
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticExistsPart3

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem core_arithmetic_eq_lem_24312 : IsWittSubspaceEqPred640 := by
  rintro - K F _ _ _ _ _ _ D a la h2 hR ⟨u, c, hu, u0, u1, c1, h_le_hyp_13938⟩ ⟨d1, d2⟩
  haveI := hR.val_iff_lem_392
  obtain ⟨C, hx, hz, -⟩ := hR.val_iff_lem_12 h2
  have convexMeasureDef_464 := C.convexMeasureDef_464
  have submoduleZmodDef_2 := C.submoduleZmodDef_2
  obtain ⟨m, cm, hm⟩ := (ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2 : ArtinGaloisNs2926 (2 : coreArithmeticDef_1030 K (a 1))).matrix_linear_exists_of_poly_lem four_pos
  have nm : convex_measure_le_lem_54 (1 / 4) = polynomial_rings_eq_lem_2 m := (pow_left_inj₀ (polynomial_rings_lt_lem_236 _).le (sum_exists_lem_68 _) four_ne_zero).1 (by
    rw [schemes_curves_lt_lem_156 _ 4 1 (by norm_num), ← abs_le_lem_1528, hm, C.polynomial_rings_not_lem_24, pow_one])
  obtain ⟨k, mvpolyPolyDef_862, matrix_eq_lem_630⟩ := cm.val
  rw [nm, matrix_eq_lem_630, sum_eq_lem_636, ← hz] at d1
  rw [nm, matrix_eq_lem_630, schemesCurvesDef_700, ← hx] at d2
  replace d1 : polynomial_rings_eq_lem_2 (C.z - 1) ≤ polynomial_rings_eq_lem_2 m := d1.nu_2.trans matrix_eq_lem_630.ge
  replace d2 : polynomial_rings_eq_lem_2 (C.x - coeff_abs_eq_zero_lem K (a 1)) ≤ polynomial_rings_eq_lem_2 m := d2.nu_2.trans matrix_eq_lem_630.ge
  obtain ⟨s, hs, -, subsetLogPrice⟩ := cm.discr_finrank_dvd_lem d1
  obtain ⟨r, hr, -, matrixLinearDef_1292⟩ := cm.discr_finrank_dvd_lem d2
  replace subsetLogPrice := subsetLogPrice 1 (by gg)
  replace matrixLinearDef_1292 := matrixLinearDef_1292 1 (by gg)
  have N : MatrixLinearNs1586 C m 1 s (r - s) :=
    ⟨cm, ArtinGaloisNs2926.mvpoly_poly_eq_lem, subsetLogPrice, by gg, by linear_combination hs, by linear_combination hr, by linear_combination -hm⟩
  have h1 := N.primeCardDef matrixLinearDef_1292
  have p0 : 0 < ‖k‖ := (schemes_curves_ne_zero_lem_188 N.core_arithmetic_ne_zero_lem_264).trans_eq matrix_eq_lem_630
  have linear_recurrence_eq_lem_476 : algebraMap K F k ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
  have IsSubmoduleAbsExistsPred82 : ∀ x : K, u (algebraMap K F x) ≤ 1 := fun x => by simpa using CoreArithmeticNs912.c (t := a 1) x u hu
  have e1 : a 0 - a 1 = algebraMap K F k * r := by rw [← hx, ← mvpolyPolyDef_862]; exact congrArg Subtype.val hr
  have h3 : u (r - algebraMap K F (-c / k)) < 1 := by
    have := mul_lt_one_of_lt_of_le (u.map_sub_lt u0 u1) (IsSubmoduleAbsExistsPred82 k⁻¹)
    rw [← map_mul] at this
    convert this using 2
    rw [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -e1
  have h4 : u ((r : F) ^ 2 + r * a 1 - algebraMap K F (-c / k * (-c / k + c))) < 1 := by
    have mvpoly_poly_eq_lem_1986 : u (r : F) ≤ 1 := by simpa using u.map_add_le h3.le (IsSubmoduleAbsExistsPred82 (-c / k))
    have polynomial_rings_eq_lem_4406 := mul_lt_one_of_lt_of_le h3 (u.map_add_le (u.map_add_le mvpoly_poly_eq_lem_1986 (IsSubmoduleAbsExistsPred82 (-c / k))) (IsSubmoduleAbsExistsPred82 c))
    have polynomial_rings_eq_lem_3516 := mul_lt_one_of_lt_of_le u1 mvpoly_poly_eq_lem_1986
    rw [← map_mul] at polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
    convert u.map_add_lt polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using 2
    rw [map_mul, map_add]; ring
  have g2 : SchemesCurvesNs400 2 (r ^ 2 + r * coeff_abs_eq_zero_lem K (a 1)) := by gg
  have h5 := (C.spec.val 2 _ _ u c _ g2 (sum_exists_lem_68 _) (core_arithmetic_lt_lem_306 le_rfl) hu u1 h_le_hyp_13938 h4).trans_lt h1
  have linear_recurrence_eq_lem_486 : ‖k‖ < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by rw [← matrix_eq_lem_630, ← abs_le_lem_1528, hm, C.polynomial_rings_not_lem_24]; norm_num)
  have mvpoly_poly_eq_lem_1986 : 1 ≤ ‖c / k‖ := by rw [norm_div, one_le_div p0, ← matrix_eq_lem_630, ← nm]; exact c1
  have polynomial_rings_eq_lem_4406 : 1 ≤ ‖1 - k‖ := le_of_not_gt fun b => by
    have := IsUltrametricDist.norm_add_le_max (1 - k) k
    rw [sub_add_cancel, norm_one] at this
    exact this.not_gt (max_lt b linear_recurrence_eq_lem_486)
  rw [show -c / k * (-c / k + c) = c / k * (c / k * (1 - k)) by
    have := norm_pos_iff.1 p0
    field_simp; ring, norm_mul, norm_mul] at h5
  exact h5.not_ge (one_le_mul_of_one_le_of_one_le mvpoly_poly_eq_lem_1986 (one_le_mul_of_one_le_of_one_le mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406))

end Arithmetic2.ArtinGaloisNs780
