import Proofs.SchemesCurves.ArtinGaloisNs780AbsSumNe
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticExistsPart7

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem ArtinGaloisNs2926.val {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t] {c : coreArithmeticDef_1030 K t} (h : ArtinGaloisNs2926 c) :
    ∃ k : K, (c : F) = algebraMap K F k ∧ polynomial_rings_eq_lem_2 c = ‖k‖ := by
  obtain ⟨k, e⟩ := h
  exact ⟨k, e, by rw [polynomial_rings_eq_lem_2, e, norm_eq_lem_218]⟩

theorem core_arithmetic_eq_lem_13806 : One := by
  intro K F _ _ _ _ _ _ D a la h2 hR hG hD
  haveI := hR.val_iff_lem_392
  obtain ⟨C, hx, hz, -⟩ := hR.val_iff_lem_12 h2
  have s1 : sum_eq_lem_636 a = (C.z - 1 : coreArithmeticDef_1030 K (a 1)) := by rw [sum_eq_lem_636, ← hz]; rfl
  have s2 : schemesCurvesDef_700 a = (C.x - coeff_abs_eq_zero_lem K (a 1) : coreArithmeticDef_1030 K (a 1)) := by rw [schemesCurvesDef_700, ← hx]; rfl
  obtain ⟨μ, val_fld_852, hμ⟩ := abs_le_lem_806 (C.z - 1) (C.x - coeff_abs_eq_zero_lem K (a 1))
  have m1 := (le_max_left _ _).trans hμ.ge
  have log_sum_prod_exists_lem := (le_max_right _ _).trans hμ.ge
  have abelian_heights_eq_lem_2914 : polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K (a 1)) < polynomial_rings_eq_lem_2 (μ ^ 4) := by
    rw [C.polynomial_rings_not_lem_24, abs_le_lem_1528, ← pow_one (1 / 2 : ℝ), ← schemes_curves_lt_lem_156 (1 / 4) 4 1 (by norm_num)]
    refine pow_lt_pow_left₀ (lt_of_not_ge fun b => hD ⟨?_, ?_⟩) (polynomial_rings_lt_lem_236 _).le four_ne_zero
    · rw [s1]; exact core_arithmetic_lt_lem_306 (m1.trans b)
    · rw [s2]; exact core_arithmetic_lt_lem_306 (log_sum_prod_exists_lem.trans b)
  obtain ⟨φ, b, δ, N⟩ := C.val_iff_lem_8 val_fld_852 abelian_heights_eq_lem_2914.le m1 log_sum_prod_exists_lem
  have val_fld_1126 := N.val_fld_1126
  have hφ : polynomial_rings_eq_lem_2 φ < 1 := by
    have := (val_fld_852.pow 4).schemes_curves_lt_lem_130 ((congrArg polynomial_rings_eq_lem_2 N.two.symm).trans_lt abelian_heights_eq_lem_2914)
    rw [abs_le_lem_1528] at this
    exact lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rwa [one_pow])
  have matrix_linear_mem_lem_1776 : C.z - 1 = μ * b := by linear_combination N.hz
  have matrix_linear_ne_zero_lem_38 : C.x - coeff_abs_eq_zero_lem K (a 1) = μ * (b + φ * δ) := by linear_combination N.hx
  rw [matrix_linear_mem_lem_1776] at s1 hμ
  rw [matrix_linear_ne_zero_lem_38] at s2 hμ
  obtain ⟨n, cn, hσ, hn⟩ : ∃ n, ArtinGaloisNs2926 n ∧ polynomial_rings_eq_lem_2 (μ * b - n * (1 + coeff_abs_eq_zero_lem K (a 1))) < 1 ∧
      (n = 0 ∧ polynomial_rings_eq_lem_2 μ < 1 ∨ polynomial_rings_eq_lem_2 n = 1 ∧ polynomial_rings_eq_lem_2 (1 + n) = 1) := by
    rcases hG with ⟨v, v1, v2, v3, -⟩ | ⟨d1, d2⟩
    · rw [v1, s1] at v3
      refine ⟨IsNormNormLePred v v1.le, norm_le_lem_280 _ _, v3.nu_2 h2 one_pos, Or.inr ⟨(norm_le_lem_290 _ _).trans v1, ?_⟩⟩
      have e : polynomial_rings_eq_lem_2 (IsNormNormLePred v v1.le - 1 : coreArithmeticDef_1030 K (a 1)) = 1 := by
        rw [← norm_eq_lem_218 (t := a 1), map_sub, map_one] at v2; exact v2
      refine (schemes_curves_eq_lem_1568 ?_).trans e
      rw [e, show 1 + IsNormNormLePred v v1.le - (IsNormNormLePred v v1.le - 1) = (2 : coreArithmeticDef_1030 K (a 1)) by ring, C.polynomial_rings_not_lem_24]; norm_num
    · rw [s1] at d1
      rw [s2] at d2
      refine ⟨0, ArtinGaloisNs2926.mvpoly_poly_eq_lem_20, ?_, Or.inl ⟨rfl, hμ.trans_lt (max_lt (d1.nu_2 h2 one_pos) (d2.nu_2 h2 one_pos))⟩⟩
      rw [zero_mul, sub_zero]; exact d1.nu_2 h2 one_pos
  obtain ⟨hm, v, c, g, s, IsNormLePred22, cc, cg, matrixDef_726, artin_galois_le_lem_2990, hs⟩ := N.mvpoly_poly_eq_lem hφ (fun h => (max_lt (val_fld_852.core_arithmetic_le_lem_36 N.core_arithmetic_ne_zero_lem_264 h)
    (val_fld_852.core_arithmetic_le_lem_36 N.core_arithmetic_ne_zero_lem_264 (schemes_curves_le_lem_88 h ((schemes_curves_le_lem_272 _ _).trans_lt hφ)))).ne hμ.symm) cn hσ hn
  obtain ⟨j, val_lt_lem_128, coreArithmeticDef_1900⟩ := (show ArtinGaloisNs2926 ((v - φ * (c + g)) * (1 + μ * (v - φ * g))) by cn).matrix_linear_exists_of_poly_lem two_pos
  have hj : polynomial_rings_eq_lem_2 (j ^ 2 - v) < 1 := (congrArg polynomial_rings_eq_lem_2 (by rw [coreArithmeticDef_1900]; ring)).trans_lt
    (schemes_curves_lt_lem_68 ((schemes_curves_le_lem_272 μ ((v - φ * (c + g)) * (v - φ * g))).trans_lt hm) ((schemes_curves_le_lem_272 φ (c + g)).trans_lt hφ))
  have IsAbsExistsPred342 : polynomial_rings_eq_lem_2 j = 1 := by
    have := (schemes_curves_eq_lem_1568 (hj.trans_eq matrixDef_726.symm)).trans matrixDef_726
    rw [abs_le_lem_1528] at this
    exact (pow_eq_one_iff_of_nonneg (sum_exists_lem_68 _) two_ne_zero).1 this
  obtain ⟨i, matrixLinearDef_166, -⟩ := val_lt_lem_128.discr_finrank_dvd_lem (g := 1) (schemes_curves_eq_zero_lem_50.trans IsAbsExistsPred342.symm).le
  have normSumDef_16 : polynomial_rings_eq_lem_2 (v - φ * (c + g)) = 1 := (schemes_curves_eq_lem_1568 (by
    rw [matrixDef_726, sub_sub_cancel_left, schemes_curves_eq_lem_2264]; exact (schemes_curves_le_lem_272 _ _).trans_lt hφ)).trans matrixDef_726
  have n1 : polynomial_rings_eq_lem_2 (μ * (v - φ * (c + g))) = polynomial_rings_eq_lem_2 μ := by rw [val_fld_852.abs_le_lem_2278, normSumDef_16, mul_one]
  have polynomial_rings_not_lem_24 : polynomial_rings_eq_lem_2 (μ * φ * j) = polynomial_rings_eq_lem_2 (μ * φ) := by rw [(val_fld_852.mul val_fld_1126).abs_le_lem_2278, IsAbsExistsPred342, mul_one]
  obtain ⟨α, a1, a2⟩ := (show ArtinGaloisNs2926 (μ * φ ^ 2) by cn).val
  obtain ⟨v₁, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (show ArtinGaloisNs2926 (μ * (v - φ * (c + g))) by cn).val
  obtain ⟨v₂, c1, -⟩ := (show ArtinGaloisNs2926 (μ * (v - φ * g)) by cn).val
  obtain ⟨ρ, d1, d2⟩ := (show ArtinGaloisNs2926 (μ * φ * j) by cn).val
  have inj := (algebraMap K F).injective
  refine ⟨α, v₁, v₂, ρ, (i * s : coreArithmeticDef_1030 K (a 1)), inj ?_, ?_, ?_, ?_, inj ?_, ?_, norm_le_lem_488 ?_, core_arithmetic_lt_lem_306 ?_⟩
  · rw [map_pow, map_ofNat, ← a1]
    exact (congrArg Subtype.val (show (μ * φ ^ 2) ^ 4 = 2 by linear_combination -N.two)).trans
      (map_ofNat (coreArithmeticDef_1030 K (a 1)).subtype 2)
  · rw [← a2, ← polynomial_rings_eq_lem_4406, n1]; exact val_fld_852.core_arithmetic_le_lem_36 N.core_arithmetic_ne_zero_lem_264 ((congrArg polynomial_rings_eq_lem_2 (pow_two φ)).trans_lt ((schemes_curves_le_lem_272 _ _).trans_lt hφ))
  · rw [← polynomial_rings_eq_lem_4406, n1]; exact hm
  · rw [← d2, polynomial_rings_not_lem_24, ← norm_eq_lem_218 (t := a 1), map_sub, ← mvpoly_poly_eq_lem_1986, ← c1]
    exact (congrArg polynomial_rings_eq_lem_2 (show μ * (v - φ * (c + g)) - μ * (v - φ * g) = μ * φ * -c by ring)).trans_le (schemes_curves_le_lem_272 _ _)
  · rw [map_pow, map_mul, map_mul, map_add, map_one, ← a1, ← mvpoly_poly_eq_lem_1986, ← c1, ← d1]
    exact congrArg Subtype.val (show (μ * φ * j) ^ 2 = μ * φ ^ 2 * (μ * (v - φ * (c + g))) * (1 + μ * (v - φ * g)) by
      linear_combination μ ^ 2 * φ ^ 2 * coreArithmeticDef_1900)
  · rw [s1, ← mvpoly_poly_eq_lem_1986, ← c1, ← d1]
    exact congrArg Subtype.val (show μ * b = μ * (v - φ * (c + g)) * coeff_abs_eq_zero_lem K (a 1) + μ * (v - φ * g) + μ * φ * j * (i * s) by
      linear_combination μ * artin_galois_le_lem_2990 + μ * φ * s * matrixLinearDef_166)
  · exact (congrArg polynomial_rings_eq_lem_2 (show (i * s) ^ 2 - coeff_abs_eq_zero_lem K (a 1) = i ^ 2 * (s ^ 2 - v * coeff_abs_eq_zero_lem K (a 1) - (j ^ 2 - v) * coeff_abs_eq_zero_lem K (a 1)) by
      linear_combination -(1 + j * i) * coeff_abs_eq_zero_lem K (a 1) * matrixLinearDef_166)).trans_lt
      ((schemes_curves_le_lem_254 _ _).trans_lt (schemes_curves_lt_lem_68 hs ((schemes_curves_le_lem_272 _ _).trans_lt hj)))
  · rw [s1, s2, ← d2, polynomial_rings_not_lem_24]
    exact (congrArg polynomial_rings_eq_lem_2 (show μ * (b + φ * δ) - μ * b = μ * φ * δ by ring)).trans_le (schemes_curves_le_lem_272 _ _)

end Arithmetic2.ArtinGaloisNs780
