import Proofs.CoreArithmetic.ArtinGaloisNs780ArtinGaloisNs1316
import Proofs.CoreArithmetic.ArtinGaloisNs780PolynomialRingsLt

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem zmod_eq_lem_698 : CoreArithmeticNs186 fun K _ _ _ _ D a la => SchemesCurvesNs180 D a la → CoreArithmeticNs3040 D a la → MatrixLinearExpansionNs K a (convex_measure_le_lem_54 (1 / 2)) →
    MatrixLinearExpansionNs K a (convex_measure_le_lem_54 (7 / 4)) := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, ⟨s, hs⟩, ⟨k, k', hβ⟩, j, hj⟩ ⟨⟨k₁, x₁, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩, k₂, x₂, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩
  haveI := hR.val_iff_lem_392
  obtain ⟨C, hx, hz, hp, -⟩ := hR.val_iff_lem_12 h2
  have convexMeasureDef_464 := C.convexMeasureDef_464
  have submoduleZmodDef_2 := C.submoduleZmodDef_2
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have le : ∀ {g : F} {q : ℝ}, Le K (a 1) g (convex_measure_le_lem_54 q) → nu_2 K (a 1) g ≤ convex_measure_le_lem_54 q := fun h =>
    (h.core_arithmetic_le_of_norm_lem_4 h2).trans (max_le le_rfl (polynomial_rings_lt_lem_236 _).le)
  have l1 : ∀ q : ℝ, 0 ≤ q → convex_measure_le_lem_54 q ≤ 1 := fun q h => Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 h)
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : coreArithmeticDef_1030 K (a 1), ArtinGaloisNs2926 g ∧ (g : F) = algebraMap K F c ∧ polynomial_rings_eq_lem_2 g = ‖c‖ :=
    fun c h => ⟨IsNormNormLePred c h, norm_le_lem_280 _ _, rfl, norm_le_lem_290 _ _⟩
  have two : ((2 : coreArithmeticDef_1030 K (a 1)) : F) = 2 := map_ofNat (coreArithmeticDef_1030 K (a 1)).subtype 2
  have IsMvpolyPolyCoeffNeZeroPred : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : coreArithmeticDef_1030 K (a 1), ArtinGaloisNs2926 g ∧ (g : F) = algebraMap K F c ∧
      polynomial_rings_eq_lem_2 g = ‖c‖ ∧ polynomial_rings_eq_lem_2 (g ^ n - 2) < polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ := lift c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
      (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num))))
    refine ⟨g, a1, a2, a3, ?_⟩
    rw [← norm_eq_lem_218 (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.polynomial_rings_not_lem_24]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : coreArithmeticDef_1030 K (a 1), ArtinGaloisNs2926 g ∧ (g : F) = algebraMap K F c ∧ polynomial_rings_eq_lem_2 (g - 1) < 1 := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    obtain ⟨g, a1, a2, -⟩ := lift c (this.trans (max_le h.le le_rfl))
    rw [← norm_eq_lem_218 (t := a 1), map_sub, map_one, ← a2] at h
    exact ⟨g, a1, a2, h⟩
  obtain ⟨ω, h_step_hyp_58796, hω⟩ := (ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2 : ArtinGaloisNs2926 (2 : coreArithmeticDef_1030 K (a 1))).matrix_linear_exists_of_poly_lem (n := 16) (by norm_num)
  have f1 : polynomial_rings_eq_lem_2 ω ^ 16 = 1 / 2 := by rw [← abs_le_lem_1528, hω, C.polynomial_rings_not_lem_24]
  obtain ⟨al, matrix_linear_ne_zero_lem_686⟩ : ∃ al, al = ω ^ 4 := ⟨_, rfl⟩
  have matrix_deriv_coeff_eq_lem : ArtinGaloisNs2926 al := matrix_linear_ne_zero_lem_686 ▸ h_step_hyp_58796.pow 4
  have polynomial_rings_le_lem_1128 : al ^ 4 = 2 := by rw [matrix_linear_ne_zero_lem_686, ← hω]; ring
  have h_step_hyp_38400 : ∀ (q : ℝ) (m : ℕ), q * (16 : ℕ) = (4 * m : ℕ) → convex_measure_le_lem_54 q = polynomial_rings_eq_lem_2 (al ^ m) := fun q m e => by
    rw [matrix_linear_ne_zero_lem_686, ← pow_mul, abs_le_lem_1528, polynomial_rings_lt_lem_186 (sum_exists_lem_68 _) f1 q _ e]
  have a0 : al ≠ 0 := by rintro rfl; exact C.schemes_curves_ne_zero_lem_44 (by simpa using polynomial_rings_le_lem_1128.symm)
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ (R : PolynomialRingsNs6 K (a 1)) w, R.ρ w al = 0 := fun R w => pow_eq_zero_iff four_ne_zero |>.1 (by
    rw [← map_pow, polynomial_rings_le_lem_1128, map_ofNat, (R.G w).two])
  have fr : ∀ {g : coreArithmeticDef_1030 K (a 1)}, ArtinGaloisNs2926 g → polynomial_rings_eq_lem_2 (g ^ 4 - 2) < polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K (a 1)) → ∃ p, ArtinGaloisNs2926 p ∧ g = al * p ∧
      ∀ (R : PolynomialRingsNs6 K (a 1)) w, R.ρ w p = 1 := fun {g} cg h => by
    obtain ⟨p, rfl, cp, -⟩ := matrix_deriv_coeff_eq_lem.discr_finrank_dvd_lem (core_arithmetic_le_lem_2528 four_ne_zero ((schemes_curves_eq_lem_1568 h).trans (congrArg polynomial_rings_eq_lem_2 polynomial_rings_le_lem_1128.symm)).le)
    refine ⟨p, cp cg, rfl, fun R w => PolynomialRingsNs6.convexMeasureDef_12 (R.G w) 2 _ 1 ?_⟩
    have := R.z ((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).schemes_curves_lt_lem_130 (g := p ^ 4 - 1) ((congrArg polynomial_rings_eq_lem_2 (by linear_combination -p ^ 4 * polynomial_rings_le_lem_1128)).trans_lt h)) w
    rw [map_sub, map_pow, map_one] at this
    linear_combination this
  obtain ⟨μ, val_fld_852, h_step_hyp_23602, h_ne_hyp_436, val_fld_5732⟩ := IsMvpolyPolyCoeffNeZeroPred v 8 (by norm_num) v1
  replace val_fld_5732 := schemes_curves_eq_lem_1568 val_fld_5732
  have hμ : polynomial_rings_eq_lem_2 μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← abs_le_lem_1528, val_fld_5732, C.polynomial_rings_not_lem_24]; norm_num)
  have core_arithmetic_ne_zero_lem_264 : μ ≠ 0 := by rintro rfl; exact (schemes_curves_ne_zero_lem_188 C.schemes_curves_ne_zero_lem_44).ne (by simpa [schemes_curves_eq_zero_lem_124] using val_fld_5732)
  rw [← h_ne_hyp_436, ← h_step_hyp_23602, sum_eq_lem_636, ← hz] at v2
  rw [← h_ne_hyp_436, ← h_step_hyp_23602, schemesCurvesDef_700, ← hx] at v3
  replace v2 : polynomial_rings_eq_lem_2 (C.z - 1 - μ * (1 + coeff_abs_eq_zero_lem K (a 1))) < polynomial_rings_eq_lem_2 μ := v2.nu_2 h2 (schemes_curves_ne_zero_lem_188 core_arithmetic_ne_zero_lem_264)
  replace v3 : polynomial_rings_eq_lem_2 (C.x - coeff_abs_eq_zero_lem K (a 1) - μ * (1 + coeff_abs_eq_zero_lem K (a 1))) < polynomial_rings_eq_lem_2 μ := v3.nu_2 h2 (schemes_curves_ne_zero_lem_188 core_arithmetic_ne_zero_lem_264)
  have m1 : polynomial_rings_eq_lem_2 (C.z - 1) ≤ polynomial_rings_eq_lem_2 μ := (congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (polynomial_rings_eq_lem_2428 v2.le (schemes_curves_le_lem_272 μ (1 + coeff_abs_eq_zero_lem K (a 1))))
  have log_sum_prod_exists_lem : polynomial_rings_eq_lem_2 (C.x - coeff_abs_eq_zero_lem K (a 1)) ≤ polynomial_rings_eq_lem_2 μ := (congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (polynomial_rings_eq_lem_2428 v3.le (schemes_curves_le_lem_272 μ (1 + coeff_abs_eq_zero_lem K (a 1))))
  have abelian_heights_eq_lem_2914 : polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K (a 1)) < polynomial_rings_eq_lem_2 (μ ^ 4) := val_fld_5732.symm.trans_lt ((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt
    ((val_fld_852.pow 4).core_arithmetic_le_lem_36 (pow_ne_zero 4 core_arithmetic_ne_zero_lem_264) ((schemes_curves_le_lem_272 μ (μ ^ 3)).trans_lt hμ)))
  obtain ⟨φ, b, δ, N⟩ := C.val_iff_lem_8 val_fld_852 abelian_heights_eq_lem_2914.le m1 log_sum_prod_exists_lem
  have hφ : polynomial_rings_eq_lem_2 (φ ^ 4) < 1 := (core_arithmetic_ne_zero_lem_14 (g := 1) (by
    rw [one_pow, schemes_curves_eq_zero_lem_50, ← pow_mul]; exact (val_fld_852.pow 4).schemes_curves_lt_lem_130 ((congrArg polynomial_rings_eq_lem_2 N.two.symm).trans_lt abelian_heights_eq_lem_2914))).trans_eq schemes_curves_eq_zero_lem_50
  have convexMeasureDef_866 : ∀ (R : PolynomialRingsNs6 K (a 1)) w, R.ρ w C.x = R.T w := fun R w => by
    have := R.z (log_sum_prod_exists_lem.trans_lt hμ) w; rwa [map_sub, sub_eq_zero] at this
  have separable_eq_lem_16 : ∀ (R : PolynomialRingsNs6 K (a 1)) w, R.ρ w C.z = 1 := fun R w => by
    have := R.z (m1.trans_lt hμ) w; rwa [map_sub, map_one, sub_eq_zero] at this
  have sep : ∀ (n : ℕ) (R : PolynomialRingsNs6 K (a 1)) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := PolynomialRingsNs712.zero' (R.core_arithmetic_mem_lem_348 w) hy ((PolynomialRingsNs712.H.mvpoly_poly_eq_lem_10 hx).mul (PolynomialRingsNs712.H.coeff_abs_eq_zero_lem.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 polynomial_rings_eq_lem_4406).resolve_right (pow_ne_zero n (PolynomialRingsNs712.core_arithmetic_ne_zero_lem_128 (R.core_arithmetic_mem_lem_348 w))), mvpoly_poly_eq_lem_1986⟩
  rw [← hz] at hβ
  replace hβ := le hβ
  have matrix_eq_lem_630 : ∀ i, ‖![k, k'] i‖ ≤ 1 := fun i => (mvpoly_poly_tot_deg_exists_lem R₀ ![coeff_abs_eq_zero_lem K (a 1) ^ 8, 1] R₀.root (fun c hc e => by
    rw [Fin.sum_univ_two] at e
    exact Fin.forall_fin_two.2 (sep 7 R₀ _ _ (hc 0) _ (hc 1) (by simpa using e))) ![k, k'] i).trans (by
      rw [Fin.sum_univ_two]
      refine (congrArg (nu_2 K (a 1)) ?_).trans_le (artin_galois_le_lem_2234 (schemes_curves_le_lem_120 (C.z ^ 8)) (hβ.trans (l1 _ (by norm_num))))
      show algebraMap K F k * a 1 ^ 8 + algebraMap K F k' * 1 = (C.z : F) ^ 8 - _
      ring)
  obtain ⟨κ, h_eq_hyp_3782, h_step_hyp_62068, -⟩ := lift k (matrix_eq_lem_630 0)
  obtain ⟨κ', h_step_hyp_24028, h_step_hyp_37544, -⟩ := lift k' (matrix_eq_lem_630 1)
  rw [← hp, ← hx, ← hz] at hj
  replace hj := le hj
  obtain ⟨j₀, val_lt_lem_128, coreArithmeticDef_1900, -⟩ := lift j (by
    have polynomial_rings_eq_lem_4406 := artin_galois_le_lem_2234 (schemes_curves_le_lem_120 C.p) (hj.trans (l1 _ (by norm_num)))
    have polynomial_rings_eq_lem_3516 : nu_2 K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg polynomial_rings_eq_lem_2 (mul_one (C.x * C.z)).symm).trans (C.core_arithmetic_prop_of_tendsto_lem_2 fun R v => by
      rw [map_mul, convexMeasureDef_866, separable_eq_lem_16, mul_one]; exact PolynomialRingsNs712.core_arithmetic_ne_zero_lem_128 (R.core_arithmetic_mem_lem_348 v))).trans schemes_curves_eq_zero_lem_50
    rwa [sub_sub_cancel, mul_assoc, convex_measure_eq_lem_3856, polynomial_rings_eq_lem_3516, mul_one] at polynomial_rings_eq_lem_4406)
  rw [← h_step_hyp_62068, ← h_step_hyp_37544] at hβ
  rw [← coreArithmeticDef_1900] at hj
  have h_le_hyp_3226 := C.core_arithmetic_exists_lem_22 val_lt_lem_128 h_eq_hyp_3782 h_step_hyp_24028 hβ hj
  rw [h_step_hyp_38400 (13 / 4) 13 (by norm_num)] at h_le_hyp_3226
  replace hj : polynomial_rings_eq_lem_2 (C.p - j₀ * C.x * C.z) < polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K (a 1)) := (hj.trans_eq (h_step_hyp_38400 _ 6 (by norm_num))).trans_lt
    ((congrArg polynomial_rings_eq_lem_2 (by linear_combination al ^ 2 * polynomial_rings_le_lem_1128)).trans_lt ((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).core_arithmetic_le_lem_36 (g := al * al) C.schemes_curves_ne_zero_lem_44
      ((R₀.ker _).2 fun w => by rw [map_mul, mvpoly_poly_tot_deg_exists_lem_18, zero_mul])))
  obtain ⟨K₁, c1, e1, u1⟩ := un k₁ witt_subspace_eq_lem_336
  obtain ⟨K₂, matrix_linear_eq_lem_12938, e2, core_arithmetic_eq_lem_20322⟩ := un k₂ core_arithmetic_exists_lem_1208
  obtain ⟨X₁, combinatoricsGraphDef_634, matrix_linear_eq_lem_9940, -, wittMvpolyPolyDef_84⟩ := IsMvpolyPolyCoeffNeZeroPred x₁ 4 (by norm_num) core_arithmetic_exists_lem_182
  obtain ⟨X₂, combinatoricsGraphDef_290, matrix_linear_eq_lem_662, -, u4⟩ := IsMvpolyPolyCoeffNeZeroPred x₂ 4 (by norm_num) polynomial_rings_eq_lem_2634
  obtain ⟨p, cp, rfl, IsMvpolyPolyCoeffEventuallyPred⟩ := fr combinatoricsGraphDef_634 wittMvpolyPolyDef_84
  obtain ⟨q, matrix_linear_prop_of_prime_lem_26, rfl, coreArithmeticDef_224⟩ := fr combinatoricsGraphDef_290 u4
  rw [← hx, ← hz, ← e1, ← matrix_linear_eq_lem_9940] at matrix_linear_ne_zero_lem_334
  rw [← hx, ← hz, ← e2, ← matrix_linear_eq_lem_662] at core_arithmetic_eq_lem_8902
  replace matrix_linear_ne_zero_lem_334 : polynomial_rings_eq_lem_2 (C.x ^ 2 + K₁ * coeff_abs_eq_zero_lem K (a 1) ^ 2 - al * p * C.z) ≤ polynomial_rings_eq_lem_2 (al ^ 2) :=
    (le matrix_linear_ne_zero_lem_334).trans_eq (h_step_hyp_38400 _ 2 (by norm_num))
  replace core_arithmetic_eq_lem_8902 : polynomial_rings_eq_lem_2 (C.z ^ 2 + K₂ * 1 ^ 2 - al * q * (C.x * coeff_abs_eq_zero_lem K (a 1))) ≤ polynomial_rings_eq_lem_2 (al ^ 2) :=
    (le core_arithmetic_eq_lem_8902).trans_eq (h_step_hyp_38400 _ 2 (by norm_num))
  obtain ⟨r, hr, -, matrixLinearDef_1292⟩ := (matrix_deriv_coeff_eq_lem.pow 2).discr_finrank_dvd_lem matrix_linear_ne_zero_lem_334
  obtain ⟨s', hs', -, subsetLogPrice⟩ := (matrix_deriv_coeff_eq_lem.pow 2).discr_finrank_dvd_lem core_arithmetic_eq_lem_8902
  replace matrixLinearDef_1292 := matrixLinearDef_1292 2 (by gg)
  replace subsetLogPrice := subsetLogPrice 2 (by gg)
  obtain ⟨d1, d2, matrix_linear_lt_lem_72, matrix_linear_le_lem_1868, -, -, matrix_linear_le_lem_2040⟩ := C.core_arithmetic_exists_lem_1020 (f := coeff_abs_eq_zero_lem K (a 1) ^ 2) (f' := C.z) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, separable_eq_lem_16, mul_one] at e)) matrixLinearDef_1292
  obtain ⟨d3, core_arithmetic_le_lem_3474, matrix_linear_ne_lem_110, h_step_hyp_23078, -, -, polynomial_rings_le_lem_1078⟩ := C.core_arithmetic_exists_lem_1020 (f := 1) (f' := C.x * coeff_abs_eq_zero_lem K (a 1)) (by gg) (by gg)
    (fun R w x hx y hy e => (sep 1 R w y hy x hx (by
      rw [map_one, map_mul, convexMeasureDef_866] at e; linear_combination e)).symm) subsetLogPrice
  have r1 : ∀ {g : coreArithmeticDef_1030 K (a 1)} (d : coreArithmeticDef_1030 K (a 1)), polynomial_rings_eq_lem_2 (g - 1) < 1 → ∀ (R : PolynomialRingsNs6 K (a 1)) w, R.ρ w (g - al ^ 2 * d) = 1 :=
    fun d h R w => by
      have := R.z h w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      rw [mvpoly_poly_tot_deg_exists_lem_18]; linear_combination this
  have r2 : ∀ {g : coreArithmeticDef_1030 K (a 1)} (d : coreArithmeticDef_1030 K (a 1)), (∀ (R : PolynomialRingsNs6 K (a 1)) w, R.ρ w g = 1) →
      ∀ (R : PolynomialRingsNs6 K (a 1)) w, R.ρ w (g + al * d) = 1 := fun d h R w => by rw [map_add, map_mul, h, mvpoly_poly_tot_deg_exists_lem_18, zero_mul, add_zero]
  have h7 := hs.nu_2 h2 one_pos
  have M : ArtinGaloisNs1316 C al (p + al * d2) (q + al * core_arithmetic_le_lem_3474) (K₁ - al ^ 2 * d1) (K₂ - al ^ 2 * d3)
      (r - (d1 * coeff_abs_eq_zero_lem K (a 1) ^ 2 + d2 * C.z)) (s' - (d3 * 1 + core_arithmetic_le_lem_3474 * (C.x * coeff_abs_eq_zero_lem K (a 1)))) j₀ :=
    ⟨matrix_deriv_coeff_eq_lem, by cn, by cn, by cn, by cn, val_lt_lem_128, polynomial_rings_le_lem_1128, fun R w => ⟨r2 _ IsMvpolyPolyCoeffEventuallyPred R w, r2 _ coreArithmeticDef_224 R w, r1 _ u1 R w, r1 _ core_arithmetic_eq_lem_20322 R w, (by
      have mvpoly_poly_eq_lem_1986 := R.z (hj.trans (by rw [C.polynomial_rings_not_lem_24]; norm_num)) w
      have polynomial_rings_eq_lem_4406 := R.z C.speed w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
      rw [convexMeasureDef_866, separable_eq_lem_16] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
      exact mul_right_cancel₀ (PolynomialRingsNs712.core_arithmetic_ne_zero_lem_128 (R.core_arithmetic_mem_lem_348 w)) (by linear_combination polynomial_rings_eq_lem_4406 - mvpoly_poly_eq_lem_1986)), convexMeasureDef_866 R w, separable_eq_lem_16 R w, mvpoly_poly_tot_deg_exists_lem_18 R w⟩,
    by gg, by gg, by linear_combination hr, by linear_combination hs', h_le_hyp_3226.1, h_le_hyp_3226.2,
    fun L π S y₀ y₁ hL val_fld_2010 hπ matrixLinearDef_936 g1 e => by
      have gp := C.gp
      refine C.coreArithmeticDef_804 L μ π _ (j₀ * y₀ - coeff_abs_eq_zero_lem K (a 1) * C.p) (j₀ * y₁ + C.p) hL val_fld_2010 abelian_heights_eq_lem_2914.le m1 log_sum_prod_exists_lem
        (((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).core_arithmetic_le_lem_36 C.schemes_curves_ne_zero_lem_44 ((congrArg polynomial_rings_eq_lem_2 (pow_two μ)).trans_lt ((schemes_curves_le_lem_272 _ _).trans_lt hμ))).trans_le hπ)
        (by gg) (by gg) (((congrArg polynomial_rings_eq_lem_2 (by rw [e]; ring)).trans_le (N.core_arithmetic_le_lem_6836 j₀)).trans_lt
        ((max_lt (((val_fld_852.pow 8).core_arithmetic_le_lem_36 (pow_ne_zero 8 core_arithmetic_ne_zero_lem_264) hφ).trans_eq val_fld_5732) hj).trans_le hπ)),
    ⟨⟨s, (pow_le_one_iff_of_nonneg (matrix_linear_le_of_matrix_lem_44 _) two_ne_zero).1 (by rw [← core_arithmetic_eq_lem_1714]; simpa using ad h7.le core_arithmetic_le_lem_5212)⟩, h7⟩,
    matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩
  have fin : ∀ {k p x y z r : coreArithmeticDef_1030 K (a 1)}, ArtinGaloisNs2926 k → ArtinGaloisNs2926 p → (∀ w, R₀.ρ w k = 1) → (∀ w, R₀.ρ w p = 1) →
      x ^ 2 + k * y ^ 2 - al * p * z = al ^ 2 * r → polynomial_rings_eq_lem_2 r ≤ polynomial_rings_eq_lem_2 (al ^ 5) → CoreArithmeticNs2110 K (a 1) (x : F) y z (convex_measure_le_lem_54 (7 / 4)) := by
    rintro k p x y z r ⟨k₀, mvpolyPolyDef_862⟩ cp mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 e polynomial_rings_eq_lem_3516
    obtain ⟨c, mvpoly_poly_eq_lem_1066⟩ := matrix_deriv_coeff_eq_lem.mul cp
    refine ⟨k₀, c, ?_, ?_, core_arithmetic_lt_lem_306 ?_⟩
    · rw [← norm_eq_lem_218 (t := a 1), map_sub, map_one, ← mvpolyPolyDef_862]
      exact (R₀.ker (k - 1)).2 fun w => by rw [map_sub, mvpoly_poly_eq_lem_1986, map_one, sub_self]
    · rw [← norm_eq_lem_218 (t := a 1), map_sub, map_pow, map_ofNat, ← mvpoly_poly_eq_lem_1066, ← two, ← C.polynomial_rings_not_lem_24]
      exact (congrArg polynomial_rings_eq_lem_2 (show (al * p) ^ 4 - 2 = 2 * (p ^ 4 - 1) by linear_combination p ^ 4 * polynomial_rings_le_lem_1128)).trans_lt
        ((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).core_arithmetic_le_lem_36 C.schemes_curves_ne_zero_lem_44 ((R₀.ker _).2 fun w => by rw [map_sub, map_pow, polynomial_rings_eq_lem_4406, map_one, one_pow, sub_self]))
    · rw [← mvpolyPolyDef_862, ← mvpoly_poly_eq_lem_1066, h_step_hyp_38400 _ 7 (by norm_num), show al ^ 7 = al ^ 2 * al ^ 5 by ring, (matrix_deriv_coeff_eq_lem.pow 2).abs_le_lem_2278]
      exact ((congrArg polynomial_rings_eq_lem_2 e).trans ((matrix_deriv_coeff_eq_lem.pow 2).abs_le_lem_2278 r)).trans_le (mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_3516 (sum_exists_lem_68 _))
  rw [MatrixLinearExpansionNs, ← hx, ← hz]
  exact ⟨fin M.coreArithmeticDef_926 M.cp (r1 _ u1 R₀) (r2 _ IsMvpolyPolyCoeffEventuallyPred R₀) M.ha M.matrix_linear_prop_of_mvpoly_poly_lem_16.1, fin (x := C.z) (y := 1) (z := C.x * coeff_abs_eq_zero_lem K (a 1)) M.cl M.matrix_linear_prop_of_prime_lem_26
    (r1 _ core_arithmetic_eq_lem_20322 R₀) (r2 _ coreArithmeticDef_224 R₀) (by linear_combination M.hc) M.matrix_linear_prop_of_mvpoly_poly_lem_16.2⟩

theorem core_arithmetic_eq_lem_15320 : MatrixLinearNs2836 := fun K F _ _ _ _ _ _ D a la h2 h c n =>
  ⟨_, Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num), zmod_eq_lem_698 K F D a la h2 h c n⟩
theorem polynomial_rings_lt_lem_56 : PolynomialRingsNs100 := fun K F _ _ _ _ _ _ D a la h2 h c _ hr ⟨⟨k, x, a1, a2, a3⟩, k', x', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ =>
  zmod_eq_lem_698 K F D a la h2 h c ⟨⟨k, x, a1, a2, fun w hw c hc => a3 w hw c (hr.le.trans hc)⟩,
    k', x', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, fun w hw c hc => polynomial_rings_eq_lem_3516 w hw c (hr.le.trans hc)⟩

end Arithmetic2.ArtinGaloisNs780
