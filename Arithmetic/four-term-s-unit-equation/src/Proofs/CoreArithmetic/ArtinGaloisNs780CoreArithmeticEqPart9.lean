import Proofs.CoreArithmetic.ArtinGaloisNs780Matrix724
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticExistsPart6
import Proofs.CoreArithmetic.ArtinGaloisNs780PolynomialRingsLt

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem core_arithmetic_eq_lem_848 : CombinatoricsGraphNs314 := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, -⟩ ⟨⟨k₁, x₁, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩, k₂, x₂, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩
  haveI := hR.val_iff_lem_392
  obtain ⟨C, hx, hz, -⟩ := hR.val_iff_lem_12 h2
  have two : ((2 : coreArithmeticDef_1030 K (a 1)) : F) = 2 := map_ofNat (coreArithmeticDef_1030 K (a 1)).subtype 2
  have IsMvpolyPolyCoeffNeZeroPred : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : coreArithmeticDef_1030 K (a 1), ArtinGaloisNs2926 g ∧ (g : F) = algebraMap K F c ∧
      polynomial_rings_eq_lem_2 g = ‖c‖ ∧ polynomial_rings_eq_lem_2 (g ^ n) = polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ : ∃ g : coreArithmeticDef_1030 K (a 1), ArtinGaloisNs2926 g ∧ (g : F) = algebraMap K F c ∧ polynomial_rings_eq_lem_2 g = ‖c‖ :=
      ⟨IsNormNormLePred c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
        (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num)))), norm_le_lem_280 _ _, rfl, norm_le_lem_290 _ _⟩
    refine ⟨g, a1, a2, a3, schemes_curves_eq_lem_1568 ?_⟩
    rw [← norm_eq_lem_218 (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.polynomial_rings_not_lem_24]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : coreArithmeticDef_1030 K (a 1), ArtinGaloisNs2926 g ∧ (g : F) = algebraMap K F c := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact ⟨IsNormNormLePred c (this.trans (max_le h.le le_rfl)), norm_le_lem_280 _ _, rfl⟩
  obtain ⟨ω, h_step_hyp_58796, hω⟩ := (ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2 : ArtinGaloisNs2926 (2 : coreArithmeticDef_1030 K (a 1))).matrix_linear_exists_of_poly_lem (n := 16) (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, w = ω ^ 2 := ⟨_, rfl⟩
  have mvpolyPolyDef_574 : ArtinGaloisNs2926 w := hw ▸ h_step_hyp_58796.pow 2
  have artin_galois_ne_zero_lem_80 : w ^ 8 = 2 := by rw [hw, ← hω]; ring
  have polynomial_rings_lt_lem_158 : w ≠ 0 := by rintro rfl; exact C.schemes_curves_ne_zero_lem_44 (by simpa using artin_galois_ne_zero_lem_80.symm)
  have h_le_hyp_5838 : max (convex_measure_le_lem_54 (7 / 4)) 0 = polynomial_rings_eq_lem_2 (w ^ 14) := by
    rw [max_eq_left (polynomial_rings_lt_lem_236 _).le, hw, ← pow_mul, abs_le_lem_1528,
      polynomial_rings_lt_lem_186 (sum_exists_lem_68 _) (by rw [← abs_le_lem_1528, hω, C.polynomial_rings_not_lem_24]) (7 / 4) (2 * 14) (by norm_num)]
  have fr : ∀ {g : coreArithmeticDef_1030 K (a 1)}, ArtinGaloisNs2926 g → polynomial_rings_eq_lem_2 (g ^ 4) = polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K (a 1)) → ∃ p, ArtinGaloisNs2926 p ∧ g = w ^ 2 * p ∧ polynomial_rings_eq_lem_2 p = 1 :=
    fun {g} cg h => by
      have e : polynomial_rings_eq_lem_2 (g ^ 4) = polynomial_rings_eq_lem_2 ((w ^ 2) ^ 4) := h.trans (congrArg polynomial_rings_eq_lem_2 (by linear_combination -artin_galois_ne_zero_lem_80))
      have e' := core_arithmetic_le_lem_2528 four_ne_zero e.ge
      obtain ⟨p, rfl, cp, -⟩ := (mvpolyPolyDef_574.pow 2).discr_finrank_dvd_lem (core_arithmetic_le_lem_2528 four_ne_zero e.le)
      exact ⟨p, cp cg, rfl, le_antisymm (schemes_curves_le_lem_120 _) (le_of_not_gt fun b => e'.not_gt ((mvpolyPolyDef_574.pow 2).core_arithmetic_le_lem_36 (pow_ne_zero 2 polynomial_rings_lt_lem_158) b))⟩
  obtain ⟨μ, val_fld_852, h_step_hyp_23602, h_ne_hyp_436, val_fld_5732⟩ := IsMvpolyPolyCoeffNeZeroPred v 8 (by norm_num) v1
  replace val_fld_5732 := val_fld_5732.trans (congrArg polynomial_rings_eq_lem_2 artin_galois_ne_zero_lem_80.symm)
  have val_fld_3294 : polynomial_rings_eq_lem_2 μ = polynomial_rings_eq_lem_2 w := le_antisymm (core_arithmetic_le_lem_2528 (by norm_num) val_fld_5732.le) (core_arithmetic_le_lem_2528 (by norm_num) val_fld_5732.ge)
  have p0 : 0 < polynomial_rings_eq_lem_2 μ := (schemes_curves_ne_zero_lem_188 polynomial_rings_lt_lem_158).trans_eq val_fld_3294.symm
  have hμ : polynomial_rings_eq_lem_2 μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← abs_le_lem_1528, val_fld_5732, artin_galois_ne_zero_lem_80, C.polynomial_rings_not_lem_24]; norm_num)
  rw [← h_ne_hyp_436, ← h_step_hyp_23602, sum_eq_lem_636, ← hz] at v2
  rw [← h_ne_hyp_436, ← h_step_hyp_23602, schemesCurvesDef_700, ← hx] at v3
  replace v2 : polynomial_rings_eq_lem_2 (C.z - 1 - μ * (1 + coeff_abs_eq_zero_lem K (a 1))) < polynomial_rings_eq_lem_2 μ := v2.nu_2 h2 p0
  replace v3 : polynomial_rings_eq_lem_2 (C.x - coeff_abs_eq_zero_lem K (a 1) - μ * (1 + coeff_abs_eq_zero_lem K (a 1))) < polynomial_rings_eq_lem_2 μ := v3.nu_2 h2 p0
  have m1 : polynomial_rings_eq_lem_2 (C.z - 1) ≤ polynomial_rings_eq_lem_2 μ := (congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (polynomial_rings_eq_lem_2428 v2.le (schemes_curves_le_lem_272 μ (1 + coeff_abs_eq_zero_lem K (a 1))))
  have log_sum_prod_exists_lem : polynomial_rings_eq_lem_2 (C.x - coeff_abs_eq_zero_lem K (a 1)) ≤ polynomial_rings_eq_lem_2 μ := (congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (polynomial_rings_eq_lem_2428 v3.le (schemes_curves_le_lem_272 μ (1 + coeff_abs_eq_zero_lem K (a 1))))
  obtain ⟨b, hb, -⟩ := val_fld_852.discr_finrank_dvd_lem m1
  obtain ⟨b', hb', -⟩ := val_fld_852.discr_finrank_dvd_lem log_sum_prod_exists_lem
  obtain ⟨K₁, c1, e1⟩ := un k₁ witt_subspace_eq_lem_336
  obtain ⟨K₂, matrix_linear_eq_lem_12938, e2⟩ := un k₂ core_arithmetic_exists_lem_1208
  obtain ⟨X₁, combinatoricsGraphDef_634, matrix_linear_eq_lem_9940, -, wittMvpolyPolyDef_84⟩ := IsMvpolyPolyCoeffNeZeroPred x₁ 4 (by norm_num) core_arithmetic_exists_lem_182
  obtain ⟨X₂, combinatoricsGraphDef_290, matrix_linear_eq_lem_662, -, u4⟩ := IsMvpolyPolyCoeffNeZeroPred x₂ 4 (by norm_num) polynomial_rings_eq_lem_2634
  obtain ⟨p, cp, rfl, polynomial_rings_exists_of_coeff_lem_6⟩ := fr combinatoricsGraphDef_634 wittMvpolyPolyDef_84
  obtain ⟨q, matrix_linear_prop_of_prime_lem_26, rfl, euclid_norm_eq_lem_8⟩ := fr combinatoricsGraphDef_290 u4
  rw [← hx, ← hz, ← e1, ← matrix_linear_eq_lem_9940] at matrix_linear_ne_zero_lem_334
  rw [← hx, ← hz, ← e2, ← matrix_linear_eq_lem_662] at core_arithmetic_eq_lem_8902
  replace matrix_linear_ne_zero_lem_334 : polynomial_rings_eq_lem_2 (C.x ^ 2 + K₁ * coeff_abs_eq_zero_lem K (a 1) ^ 2 - w ^ 2 * p * C.z) ≤ polynomial_rings_eq_lem_2 (w ^ 14) := (matrix_linear_ne_zero_lem_334.core_arithmetic_le_of_norm_lem_4 h2).trans_eq h_le_hyp_5838
  replace core_arithmetic_eq_lem_8902 : polynomial_rings_eq_lem_2 (C.z ^ 2 + K₂ * 1 ^ 2 - w ^ 2 * q * (C.x * coeff_abs_eq_zero_lem K (a 1))) ≤ polynomial_rings_eq_lem_2 (w ^ 14) := (core_arithmetic_eq_lem_8902.core_arithmetic_le_of_norm_lem_4 h2).trans_eq h_le_hyp_5838
  obtain ⟨r, hr, -⟩ := (mvpolyPolyDef_574.pow 14).discr_finrank_dvd_lem matrix_linear_ne_zero_lem_334
  obtain ⟨s, hs, -⟩ := (mvpolyPolyDef_574.pow 14).discr_finrank_dvd_lem core_arithmetic_eq_lem_8902
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, al, f1, f2, d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266⟩ := C.core_arithmetic_eq_lem_13896 (a := b) (b := b') (s := s) val_fld_852
    (by linear_combination hb) (by linear_combination hb')
    (val_fld_852.schemes_curves_lt_lem_130 ((congrArg polynomial_rings_eq_lem_2 (by linear_combination -hb)).trans_lt v2))
    (val_fld_852.schemes_curves_lt_lem_130 ((congrArg polynomial_rings_eq_lem_2 (by linear_combination -hb')).trans_lt v3)) mvpolyPolyDef_574 artin_galois_ne_zero_lem_80 val_fld_3294 cp matrix_linear_prop_of_prime_lem_26 c1 matrix_linear_eq_lem_12938 polynomial_rings_exists_of_coeff_lem_6 euclid_norm_eq_lem_8 hr
    (by linear_combination hs)
  obtain ⟨core_arithmetic_le_lem_1694, y2, -, -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := matrix_linear_prop_lem_442 C d1 d2 d3 core_arithmetic_le_lem_3474 combinatorics_graph_eq_lem_3330 g1 g2 coreArithmeticDef_2204 (log_sum_prod_exists_lem.trans_lt hμ) (m1.trans_lt hμ) artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 artin_galois_eq_lem_4184 matrix_linear_eq_lem_266
  refine core_arithmetic_prop_lem_2350 a hR.1.one core_arithmetic_le_lem_1694 y2 al (congrArg Subtype.val mvpolyPolyDef_950) (congrArg Subtype.val core_arithmetic_eq_lem_9840)
    ((congrArg Subtype.val coreArithmeticDef_2204).trans two) ?_ ?_
  · rw [← hx, ← hz]; exact congrArg Subtype.val prop_fld_68
  · rw [← hx, ← hz]; exact congrArg Subtype.val prop_fld_1064

end Arithmetic2.ArtinGaloisNs780
