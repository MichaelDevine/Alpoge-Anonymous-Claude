import Proofs.CoreArithmetic.ArtinGaloisNs780ModuleUnit
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmetic1898

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem polynomial_rings_lt_lem_186 {f : ℝ} (linear_recurrence_eq_lem_96 : 0 ≤ f) (h : f ^ 16 = 1 / 2) (q : ℝ) (m : ℕ) (e : q * (16 : ℕ) = m) : f ^ m = convex_measure_le_lem_54 q :=
  (pow_left_inj₀ (pow_nonneg linear_recurrence_eq_lem_96 m) (polynomial_rings_lt_lem_236 q).le (by norm_num : 16 ≠ 0)).1 (by
    rw [schemes_curves_lt_lem_156 q 16 m e, ← h, ← pow_mul, ← pow_mul, mul_comm])

theorem core_arithmetic_subset_lem_60 : IsCombinatoricsGraphEqPred := by
  rintro hSp K F _ _ _ _ _ _ D a la h2 hR ⟨α, v₁, v₂, ρ, s, hα, h1, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩
  haveI := hR.val_iff_lem_392
  obtain ⟨C, hx, hz, hp, hz', h12⟩ := hR.val_iff_lem_12 h2
  have s1 : sum_eq_lem_636 a = (C.z - 1 : coreArithmeticDef_1030 K (a 1)) := by rw [sum_eq_lem_636, ← hz]; rfl
  have s2 : schemesCurvesDef_700 a = (C.x - coeff_abs_eq_zero_lem K (a 1) : coreArithmeticDef_1030 K (a 1)) := by rw [schemesCurvesDef_700, ← hx]; rfl
  have polynomial_rings_not_lem_24 : ‖v₂‖ ≤ max ‖v₁‖ ‖ρ‖ := by
    have := IsUltrametricDist.norm_add_le_max v₁ (v₂ - v₁)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le_max le_rfl h4)
  have h_norm_hyp_54 : ‖ρ‖ < 1 := lt_of_not_ge fun b => by
    have mvpoly_poly_eq_lem_1986 := (IsUltrametricDist.norm_add_le_max 1 v₂).trans
      (max_le (norm_one.le.trans b) (polynomial_rings_not_lem_24.trans (max_le (h3.le.trans b) le_rfl)))
    have polynomial_rings_eq_lem_4406 := congrArg norm h5
    rw [norm_pow, norm_mul, norm_mul] at polynomial_rings_eq_lem_4406
    have polynomial_rings_eq_lem_3516 : ‖α‖ * ‖v₁‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h1.trans h3) h3.le
    nlinarith [mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 (mul_nonneg (norm_nonneg α) (norm_nonneg v₁))]
  have convexMeasureDef_106 := polynomial_rings_not_lem_24.trans_lt (max_lt h3 h_norm_hyp_54)
  have h_eq_hyp_3808 := h7.nu_2 h2 one_pos
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : coreArithmeticDef_1030 K (a 1), ArtinGaloisNs2926 g ∧ (g : F) = algebraMap K F c ∧ polynomial_rings_eq_lem_2 g = ‖c‖ :=
    fun c h => ⟨IsNormNormLePred c h, norm_le_lem_280 _ _, rfl, norm_le_lem_290 _ _⟩
  obtain ⟨μ, val_fld_852, h_step_hyp_23602, h_ne_hyp_436⟩ := lift v₁ h3.le
  obtain ⟨ν, h_card_le_hyp_142, h_step_hyp_30360, h_eq_hyp_5352⟩ := lift v₂ convexMeasureDef_106.le
  obtain ⟨r, cr, coreArithmeticDef_1504, norm_sum_eq_lem_28⟩ := lift ρ h_norm_hyp_54.le
  obtain ⟨β, cβ, eβ, nβ⟩ := lift α (h1.trans h3).le
  obtain ⟨S, rfl⟩ : ∃ S : coreArithmeticDef_1030 K (a 1), (S : F) = s := ⟨⟨s, (pow_le_one_iff_of_nonneg (matrix_linear_le_of_matrix_lem_44 _) two_ne_zero).1 (by
    rw [← core_arithmetic_eq_lem_1714]; simpa using ad h_eq_hyp_3808.le core_arithmetic_le_lem_5212)⟩, rfl⟩
  have hS : polynomial_rings_eq_lem_2 (S ^ 2 - coeff_abs_eq_zero_lem K (a 1)) < 1 := h_eq_hyp_3808
  have e1 : β ^ 4 = 2 := Subtype.ext ((show (β : F) ^ 4 = 2 by rw [eβ, ← map_pow, hα, map_ofNat]).trans
    (map_ofNat (coreArithmeticDef_1030 K (a 1)).subtype 2).symm)
  have e2 : r ^ 2 = β * μ * (1 + ν) := Subtype.ext (show (r : F) ^ 2 = β * μ * (1 + ν) by
    rw [coreArithmeticDef_1504, eβ, h_step_hyp_23602, h_step_hyp_30360, ← map_pow, h5, map_mul, map_mul, map_add, map_one])
  have matrix_linear_eq_lem_9940 : C.z - 1 = μ * coeff_abs_eq_zero_lem K (a 1) + ν + r * S := Subtype.ext (by rw [← s1, core_arithmetic_eq_lem_23628, ← h_step_hyp_23602, ← h_step_hyp_30360, ← coreArithmeticDef_1504]; rfl)
  have matrix_linear_eq_lem_662 : polynomial_rings_eq_lem_2 (ν - μ) ≤ polynomial_rings_eq_lem_2 r := by
    rw [norm_sum_eq_lem_28]; refine le_trans (le_of_eq ?_) h4
    rw [norm_sub_rev, ← norm_eq_lem_218 (t := a 1), map_sub, ← h_step_hyp_23602, ← h_step_hyp_30360]; rfl
  have matrix_linear_eq_lem_8308 : polynomial_rings_eq_lem_2 (C.x - coeff_abs_eq_zero_lem K (a 1) - (C.z - 1)) ≤ polynomial_rings_eq_lem_2 r := by rw [s1, s2] at h_dvd_hyp_98; rw [norm_sum_eq_lem_28]; exact h_dvd_hyp_98.nu_2
  have hβ : polynomial_rings_eq_lem_2 β < polynomial_rings_eq_lem_2 μ := by rwa [nβ, h_ne_hyp_436]
  have hμ : polynomial_rings_eq_lem_2 μ < 1 := by rwa [h_ne_hyp_436]
  have hr : polynomial_rings_eq_lem_2 r ≤ polynomial_rings_eq_lem_2 μ := (core_arithmetic_ne_zero_lem_14 (((congrArg polynomial_rings_eq_lem_2 e2).trans_le (schemes_curves_le_lem_272 _ _)).trans_lt (core_arithmetic_ne_zero_lem_184 hβ le_rfl))).le
  have m1 : polynomial_rings_eq_lem_2 (C.z - 1) ≤ polynomial_rings_eq_lem_2 μ := (congrArg polynomial_rings_eq_lem_2 (by linear_combination matrix_linear_eq_lem_9940)).trans_le
    (polynomial_rings_eq_lem_2428 (polynomial_rings_eq_lem_2428 (schemes_curves_le_lem_272 μ (1 + coeff_abs_eq_zero_lem K (a 1))) (matrix_linear_eq_lem_662.trans hr)) ((schemes_curves_le_lem_272 r S).trans hr))
  have abelian_heights_eq_lem_2914 : polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K (a 1)) < polynomial_rings_eq_lem_2 (μ ^ 4) := by
    rw [← e1, abs_le_lem_1528, abs_le_lem_1528]; exact pow_lt_pow_left₀ hβ (sum_exists_lem_68 _) four_ne_zero
  obtain ⟨φ, b, δ, N⟩ := C.val_iff_lem_8 val_fld_852 abelian_heights_eq_lem_2914.le m1 ((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (polynomial_rings_eq_lem_2428 (matrix_linear_eq_lem_8308.trans hr) m1))
  obtain ⟨π, val_fld_2010, rfl⟩ := N.val_fld_1126.matrix_linear_exists_of_poly_lem two_pos
  have hπ : polynomial_rings_eq_lem_2 π < 1 := by
    have := (val_fld_852.pow 4).schemes_curves_lt_lem_130 ((congrArg polynomial_rings_eq_lem_2 N.two.symm).trans_lt abelian_heights_eq_lem_2914)
    rw [← pow_mul, abs_le_lem_1528] at this
    exact lt_of_pow_lt_pow_left₀ _ zero_le_one (by rwa [one_pow])
  have core_arithmetic_eq_lem_18972 : r ^ 8 = (μ * π ^ 2) ^ 8 * (1 + ν) ^ 4 := by
    rw [show r ^ 8 = (r ^ 2) ^ 4 by ring, e2]; linear_combination μ ^ 4 * (1 + ν) ^ 4 * (e1 + N.two)
  have h_eq_hyp_5750 := core_arithmetic_le_lem_2528 (by norm_num) ((congrArg polynomial_rings_eq_lem_2 core_arithmetic_eq_lem_18972).trans_le (schemes_curves_le_lem_272 _ _))
  obtain ⟨j, coreArithmeticDef_1900, -⟩ := (val_fld_852.mul N.val_fld_1126).discr_finrank_dvd_lem h_eq_hyp_5750
  obtain ⟨w, primeSpectrumIdealPrimeSpectrumDef_10, mvpolyPolyDef_574, -⟩ := (val_fld_852.mul N.val_fld_1126).discr_finrank_dvd_lem (matrix_linear_eq_lem_662.trans h_eq_hyp_5750)
  replace mvpolyPolyDef_574 := mvpolyPolyDef_574 (h_card_le_hyp_142.core_arithmetic_prop_lem_12 val_fld_852)
  have witt_subspace_eq_lem_2668 : j ^ 2 ^ 3 = (1 + ν) ^ 4 :=
    mul_left_cancel₀ (pow_ne_zero 8 (mul_ne_zero N.core_arithmetic_ne_zero_lem_264 N.schemesCurvesDef_408)) (by rw [← core_arithmetic_eq_lem_18972, coreArithmeticDef_1900]; ring)
  have matrix_linear_eq_lem_13958 : b = 1 + coeff_abs_eq_zero_lem K (a 1) + π ^ 2 * (j * S + w) :=
    mul_left_cancel₀ N.core_arithmetic_ne_zero_lem_264 (by linear_combination matrix_linear_eq_lem_9940 - N.hz + primeSpectrumIdealPrimeSpectrumDef_10 + S * coreArithmeticDef_1900)
  obtain ⟨R, -⟩ := C.red [] trivial
  have matrix_linear_mem_lem_962 : SchemesCurvesNs400 1 (j * S) := by
    have := N.ga
    have e : b - 1 - coeff_abs_eq_zero_lem K (a 1) - π ^ 2 * w = π ^ 2 * (j * S) := by linear_combination matrix_linear_eq_lem_13958
    obtain ⟨y, hy, -, gy⟩ := N.val_fld_1126.discr_finrank_dvd_lem ((congrArg polynomial_rings_eq_lem_2 e).trans_le (schemes_curves_le_lem_272 _ _))
    rw [mul_left_cancel₀ N.schemesCurvesDef_408 (e.symm.trans hy)]; exact gy 1 (by gg)
  obtain ⟨b', c, r', n, Q, M⟩ := N.coeffSumDef_2 hμ hπ val_fld_2010 mvpolyPolyDef_574 matrix_linear_mem_lem_962 matrix_linear_eq_lem_13958 ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) witt_subspace_eq_lem_2668
    have a2 := R.z hS v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 ⊢
    rw [R.z (h_eq_hyp_5352.trans_lt convexMeasureDef_106), add_zero, one_pow] at a1
    rw [PolynomialRingsNs6.convexMeasureDef_12 (R.G v) 3 (R.ρ v j) 1 (by rw [a1, one_pow]), one_mul, a2])
  have l1 : C.z - 1 - μ * (1 + coeff_abs_eq_zero_lem K (a 1)) = μ * (π * (π * (j * S + w))) := by linear_combination N.hz + μ * matrix_linear_eq_lem_13958
  have sqrtNormIntegralDef : C.x - coeff_abs_eq_zero_lem K (a 1) - μ * (1 + coeff_abs_eq_zero_lem K (a 1)) = μ * (π * (π * (j * S + w + δ))) := by
    linear_combination N.hx + μ * matrix_linear_eq_lem_13958
  have core_arithmetic_le_lem_1308 : ∀ {y z : coreArithmeticDef_1030 K (a 1)}, y = μ * (π * z) → polynomial_rings_eq_lem_2 y < polynomial_rings_eq_lem_2 μ := fun e =>
    (congrArg polynomial_rings_eq_lem_2 e).trans_lt (val_fld_852.core_arithmetic_le_lem_36 N.core_arithmetic_ne_zero_lem_264 ((schemes_curves_le_lem_272 _ _).trans_lt hπ))
  have core_arithmetic_le_lem_2090 : ∀ {y z : coreArithmeticDef_1030 K (a 1)}, y - μ * (1 + coeff_abs_eq_zero_lem K (a 1)) = μ * (π * z) →
      ArtinGaloisFramesNs K (a 1) ((y : F) ^ 2 - (algebraMap K F v₁ * (1 + a 1)) ^ 2) (‖v₁‖ ^ 2) := fun {y z} e => by
    rw [← h_ne_hyp_436, ← h_step_hyp_23602, ← abs_le_lem_1528]
    exact norm_le_lem_488 ((congrArg polynomial_rings_eq_lem_2 (show y ^ 2 - (μ * (1 + coeff_abs_eq_zero_lem K (a 1))) ^ 2 = _ by
      linear_combination (y - μ * (1 + coeff_abs_eq_zero_lem K (a 1))) * e)).trans_lt
      (core_arithmetic_ne_zero_lem_184 (core_arithmetic_le_lem_1308 e) (schemes_curves_le_lem_272 μ (π * z + 2 * (1 + coeff_abs_eq_zero_lem K (a 1))))))
  obtain ⟨f1, f2, ⟨k, k', ⟨k₀, mvpolyPolyDef_862⟩, ⟨k₁, h_sum_hyp_294⟩, linear_recurrence_eq_lem_228⟩, ⟨i, ⟨i₀, matrixLinearDef_166⟩, linear_recurrence_eq_lem_836⟩, l, l', ⟨l₀, el⟩, ⟨l₁, schemes_curves_eq_of_prime_lem⟩, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944⟩ :=
    M.fin fun k k' m ⟨k₀, mvpolyPolyDef_862⟩ ⟨k₁, h_sum_hyp_294⟩ cm m0 a1 a2 => by
      obtain ⟨m₀, -, nm⟩ := cm.val
      have p1 := schemes_curves_ne_zero_lem_188 N.core_arithmetic_ne_zero_lem_264
      obtain ⟨c, hc⟩ := hSp K F D a la h2 hR v₁ 0 k₀ k₁ (polynomial_rings_eq_lem_2 (μ * m)) (schemes_curves_ne_zero_lem_188 (mul_ne_zero N.core_arithmetic_ne_zero_lem_264 m0)) h3 (by simp)
        (by rw [map_zero, zero_mul, add_zero, s1]; exact core_arithmetic_le_lem_2090 l1)
        (by rw [map_zero, zero_mul, zero_mul, add_zero, s2]; exact core_arithmetic_le_lem_2090 sqrtNormIntegralDef)
        (by rw [← h12, ← mvpolyPolyDef_862, ← hx]; exact core_arithmetic_lt_lem_306 a1) (by rw [← hz', ← h_sum_hyp_294, ← hz]; exact core_arithmetic_lt_lem_306 a2)
        (norm_pos_iff.1 (p1.trans_eq h_ne_hyp_436))
      rw [val_fld_852.abs_le_lem_2278, ← h_ne_hyp_436, mul_div_cancel_left₀ _ p1.ne', nm, ← hp, ← hx, ← hz] at hc
      have mvpoly_poly_eq_lem_1986 := hc.nu_2.trans nm.ge
      have polynomial_rings_eq_lem_4406 := artin_galois_le_lem_2234 (schemes_curves_le_lem_120 C.p) (mvpoly_poly_eq_lem_1986.trans (schemes_curves_le_lem_120 m))
      have polynomial_rings_eq_lem_3516 : nu_2 K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg polynomial_rings_eq_lem_2 (mul_one (C.x * C.z)).symm).trans (C.core_arithmetic_prop_of_tendsto_lem_2 fun R v => by
        rw [map_mul, M.convexMeasureDef_866, M.separable_eq_lem_16, mul_one]; exact PolynomialRingsNs712.core_arithmetic_ne_zero_lem_128 (R.core_arithmetic_mem_lem_348 v))).trans schemes_curves_eq_zero_lem_50
      rw [sub_sub_cancel, mul_assoc, convex_measure_eq_lem_3856, polynomial_rings_eq_lem_3516, mul_one] at polynomial_rings_eq_lem_4406
      exact ⟨IsNormNormLePred c polynomial_rings_eq_lem_4406, norm_le_lem_280 _ _, mvpoly_poly_eq_lem_1986⟩
  rw [abs_le_lem_1528] at f1 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 matrix_linear_eq_zero_lem_944
  rw [polynomial_rings_lt_lem_186 (sum_exists_lem_68 _) f1 (7 / 4) 28 (by norm_num)] at linear_recurrence_eq_lem_228
  rw [polynomial_rings_lt_lem_186 (sum_exists_lem_68 _) f1 (3 / 2) 24 (by norm_num)] at linear_recurrence_eq_lem_836
  rw [polynomial_rings_lt_lem_186 (sum_exists_lem_68 _) f1 (1 / 2) 8 (by norm_num)] at matrix_linear_eq_zero_lem_944
  have two : ((2 : coreArithmeticDef_1030 K (a 1)) : F) = 2 := map_ofNat (coreArithmeticDef_1030 K (a 1)).subtype 2
  refine ⟨⟨⟨v₁, ?_, ?_, ?_⟩, ⟨_, h7⟩, ⟨k₀, k₁, ?_⟩, i₀, ?_⟩, l₀, l₁, ?_, ?_, ?_⟩
  · rw [← norm_eq_lem_218 (t := a 1), map_sub, map_pow, map_ofNat, ← h_step_hyp_23602, ← two]; exact f2
  · rw [s1, ← h_ne_hyp_436, ← h_step_hyp_23602]; exact norm_le_lem_488 (core_arithmetic_le_lem_1308 l1)
  · rw [s2, ← h_ne_hyp_436, ← h_step_hyp_23602]; exact norm_le_lem_488 (core_arithmetic_le_lem_1308 sqrtNormIntegralDef)
  · rw [← hz, ← mvpolyPolyDef_862, ← h_sum_hyp_294]; exact core_arithmetic_lt_lem_306 linear_recurrence_eq_lem_228
  · rw [← hp, ← hx, ← hz, ← matrixLinearDef_166]; exact core_arithmetic_lt_lem_306 linear_recurrence_eq_lem_836
  · rw [← norm_eq_lem_218 (t := a 1), map_sub, map_one, ← el]; exact linear_recurrence_eq_lem_360
  · rw [← norm_eq_lem_218 (t := a 1), map_sub, map_pow, map_ofNat, ← schemes_curves_eq_of_prime_lem, ← two]; exact linear_recurrence_iff_lem_14
  · rw [← hx, ← hz, ← el, ← schemes_curves_eq_of_prime_lem]; exact core_arithmetic_lt_lem_306 matrix_linear_eq_zero_lem_944

end Arithmetic2.ArtinGaloisNs780
