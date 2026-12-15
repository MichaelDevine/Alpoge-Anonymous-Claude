module
public import Proofs.WittSubspace.IntegralDefsArtinGaloisMem

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves

theorem core_arithmetic_ne_zero_lem_364 : WittSubspaceStruct40 := by
  intro F _ _ w a b x y hE hx hy hd
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : (3 * x ^ 2 + a) / 2 ≠ 0 := div_ne_zero hd h2
  have h_step_hyp_55976 : ∀ u v : F, w (u - v) ≤ w u + w v := fun u v => by
    simpa [sub_eq_add_neg] using w.add_le u (-v)
  refine ⟨fun μ hA hB hC => ?_, fun hna core_arithmetic_eq_lem_23628 ha hb hx1 hΔ => ?_⟩
  · have hμ : 0 ≤ μ := (w.nonneg _).trans hA
    have e1 : 3 * x = (3 * x ^ 2 + a) / 2 / y * (3 * x * y / ((3 * x ^ 2 + a) / 2)) := by
      field_simp
    have e2 : 3 * y = 3 * x * (y / x) := by field_simp
    have matrix_linear_eq_lem_9940 : 3 * a = 2 * (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y)) - (3 * x) ^ 2 := by
      field_simp
      ring
    have matrix_linear_eq_lem_662 : 27 * b = 3 * (3 * y) ^ 2 - (3 * x) ^ 3 - 3 * (3 * a) * (3 * x) := by
      linear_combination -27 * hE
    have abelianHeightsDef_260 : w (3 * x) ≤ μ ^ 2 := by
      rw [e1, map_mul, show μ ^ 2 = μ * μ by ring]
      exact mul_le_mul hB hC (w.nonneg _) hμ
    have wittSubspaceDef_1018 : w (3 * y) ≤ μ ^ 3 := by
      rw [e2, map_mul, show μ ^ 3 = μ ^ 2 * μ by ring]
      exact mul_le_mul abelianHeightsDef_260 hA (w.nonneg _) (by positivity)
    have mvpolyPolyMatrixDef_106 : w (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y)) ≤ μ ^ 4 := by
      rw [map_mul, map_mul, show μ ^ 4 = μ ^ 2 * μ * μ by ring]
      exact mul_le_mul (mul_le_mul abelianHeightsDef_260 hA (w.nonneg _) (by positivity)) hB (w.nonneg _) (by positivity)
    have h_step_hyp_58088 : w ((3 * x) ^ 2) ≤ μ ^ 4 := by
      rw [map_pow, show μ ^ 4 = (μ ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) abelianHeightsDef_260 2
    have h_step_hyp_21010 : w ((3 * x) ^ 3) ≤ μ ^ 6 := by
      rw [map_pow, show μ ^ 6 = (μ ^ 2) ^ 3 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) abelianHeightsDef_260 3
    have h_step_hyp_202 : w ((3 * y) ^ 2) ≤ μ ^ 6 := by
      rw [map_pow, show μ ^ 6 = (μ ^ 3) ^ 2 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) wittSubspaceDef_1018 2
    have h_step_hyp_38308 : w (2 : F) ≤ 2 := by
      have := w.add_le (1 : F) 1
      rw [one_add_one_eq_two, map_one] at this
      linarith
    have h_step_hyp_40616 : w (3 : F) ≤ 3 := by
      have := w.add_le (2 : F) 1
      rw [show (2 : F) + 1 = 3 by norm_num, map_one] at this
      linarith
    have coreArithmeticDef_1110 : w (3 * a) ≤ 3 * μ ^ 4 := by
      rw [matrix_linear_eq_lem_9940]
      refine (h_step_hyp_55976 _ _).trans ?_
      rw [map_mul]
      nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
    have h_le_hyp_10830 : 0 ≤ μ ^ 4 := by positivity
    have h_le_hyp_15306 : 0 ≤ μ ^ 2 := by positivity
    refine ⟨⟨by push_cast; linarith, fun _ => abelianHeightsDef_260⟩, ⟨by push_cast; exact coreArithmeticDef_1110, fun hna => ?_⟩, ⟨?_, fun hna => ?_⟩⟩
    · have complexAnalyticDef_38 : w (2 : F) ≤ 1 := by
        exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 2)
      rw [matrix_linear_eq_lem_9940, sub_eq_add_neg]
      refine (hna _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
      · rwa [map_neg_eq_map]
    · have matrix_linear_le_lem_2088 : w (3 * (3 * a) * (3 * x)) ≤ 3 * (3 * μ ^ 4) * μ ^ 2 := by
        rw [map_mul, map_mul]
        exact mul_le_mul (mul_le_mul h_step_hyp_40616 coreArithmeticDef_1110 (w.nonneg _) (by norm_num)) abelianHeightsDef_260 (w.nonneg _) (by positivity)
      have t1 : w (3 * (3 * y) ^ 2) ≤ 3 * μ ^ 6 := by
        rw [map_mul]
        exact mul_le_mul h_step_hyp_40616 h_step_hyp_202 (w.nonneg _) (by norm_num)
      rw [matrix_linear_eq_lem_662]
      push_cast
      have s1 := h_step_hyp_55976 (3 * (3 * y) ^ 2 - (3 * x) ^ 3) (3 * (3 * a) * (3 * x))
      have s2 := h_step_hyp_55976 (3 * (3 * y) ^ 2) ((3 * x) ^ 3)
      linarith
    · have complexAnalyticDef_128 : w (3 : F) ≤ 1 := by
        exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 3)
      have h_step_hyp_4720 : w (3 * a) ≤ μ ^ 4 := by
        rw [matrix_linear_eq_lem_9940, sub_eq_add_neg]
        have complexAnalyticDef_38 : w (2 : F) ≤ 1 := by
          exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 2)
        refine (hna _ _).trans (max_le ?_ ?_)
        · rw [map_mul]
          nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
        · rwa [map_neg_eq_map]
      have hneg : ∀ u v : F, w (u - v) ≤ max (w u) (w v) := fun u v => by
        rw [sub_eq_add_neg, ← map_neg_eq_map w v]
        exact hna _ _
      rw [matrix_linear_eq_lem_662]
      refine (hneg _ _).trans (max_le ((hneg _ _).trans (max_le ?_ h_step_hyp_21010)) ?_)
      · rw [map_mul]
        nlinarith [w.nonneg (3 : F), w.nonneg ((3 * y) ^ 2)]
      · rw [map_mul, map_mul, show μ ^ 6 = μ ^ 4 * μ ^ 2 by ring]
        rw [mul_assoc]
        exact (mul_le_of_le_one_left (mul_nonneg (w.nonneg _) (w.nonneg _)) complexAnalyticDef_128).trans
          (mul_le_mul h_step_hyp_4720 abelianHeightsDef_260 (w.nonneg _) (by positivity))
  · have hn : ∀ n : ℕ, w (n : F) ≤ 1 := fun n => hna.apply_natCast_le_one (by simp) (by simp)
    have matrix_linear_le_lem_250 : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u + v) ≤ 1 := fun u v hu core_arithmetic_eq_lem_15176 =>
      (hna u v).trans (max_le hu core_arithmetic_eq_lem_15176)
    have hsub : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u - v) ≤ 1 := fun u v hu core_arithmetic_eq_lem_15176 => by
      rw [sub_eq_add_neg]
      exact matrix_linear_le_lem_250 _ _ hu (by rwa [map_neg_eq_map])
    have hmul : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u * v) ≤ 1 := fun u v hu core_arithmetic_eq_lem_15176 => by
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.nonneg _) hu).trans core_arithmetic_eq_lem_15176
    have deriv_coeff_nat_deg_le_lem_6 : ∀ (u : F) (k : ℕ), w u ≤ 1 → w (u ^ k) ≤ 1 := fun u k hu => by
      rw [map_pow]
      exact pow_le_one₀ (w.nonneg _) hu
    have convexMeasureDef_106 : w (3 : F) ≤ 1 := by exact_mod_cast hn 3
    have polynomial_rings_le_lem_1608 : w (4 : F) ≤ 1 := by exact_mod_cast hn 4
    have polynomial_rings_le_lem_1080 : w (6 : F) ≤ 1 := by exact_mod_cast hn 6
    have h_le_hyp_3226 : w (9 : F) ≤ 1 := by exact_mod_cast hn 9
    have h_step_hyp_24958 : w (18 : F) ≤ 1 := by exact_mod_cast hn 18
    have h_step_hyp_13166 : w (27 : F) ≤ 1 := by exact_mod_cast hn 27
    have complexAnalyticDef_38 : w (2 : F) = 1 := by
      have h2' : w (2 : F) ≤ 1 := by exact_mod_cast hn 2
      have h23 : w (2 : F) * w 3 = 1 := by
        rw [← map_mul, show (2 : F) * 3 = 6 by norm_num, core_arithmetic_eq_lem_23628]
      nlinarith [w.nonneg (2 : F), w.nonneg (3 : F)]
    have unit : ∀ u : F, w u < 1 → w (u + 1) = 1 := fun u hu => by
      have := IsNonarchimedean.add_eq_right_of_lt (f_neg := fun c => map_neg_eq_map w c)
        (h_lt := (show w u < w 1 by rwa [map_one])) (hna := hna)
      rwa [map_one] at this
    have hwy : w y ≤ 1 := by
      have h : w (y ^ 2) ≤ 1 := by
        rw [hE]
        exact matrix_linear_le_lem_250 _ _ (matrix_linear_le_lem_250 _ _ (deriv_coeff_nat_deg_le_lem_6 _ _ hx1) (hmul _ _ ha hx1)) hb
      rw [map_pow] at h
      nlinarith [w.nonneg y]
    have hwf : w (3 * x ^ 2 + a) ≤ 1 := matrix_linear_le_lem_250 _ _ (hmul _ _ convexMeasureDef_106 (deriv_coeff_nat_deg_le_lem_6 _ _ hx1)) ha
    by_cases hy1 : w y = 1
    · refine Or.inl ⟨hy1, ?_⟩
      rcases hx1.lt_or_eq with hlt | heq
      · exact Or.inr (unit x hlt)
      · exact Or.inl heq
    · have hylt : w y < 1 := lt_of_le_of_ne hwy hy1
      have hf : w (3 * x ^ 2 + a) = 1 := by
        by_contra coeff_ne_zero_of_val_lem
        have hflt : w (3 * x ^ 2 + a) < 1 := lt_of_le_of_ne hwf coeff_ne_zero_of_val_lem
        have coreArithmeticDef_2274 : 4 * a ^ 3 + 27 * b ^ 2 =
            (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) * (3 * x ^ 2 + a) - (18 * a * x - 27 * b) * y ^ 2 := by
          linear_combination (18 * a * x - 27 * b) * hE
        have h_step_hyp_29826 : w (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) ≤ 1 :=
          hsub _ _ (matrix_linear_le_lem_250 _ _ (hmul _ _ polynomial_rings_le_lem_1608 (deriv_coeff_nat_deg_le_lem_6 _ _ ha)) (hmul _ _ (hmul _ _ polynomial_rings_le_lem_1080 ha) (deriv_coeff_nat_deg_le_lem_6 _ _ hx1)))
            (hmul _ _ (hmul _ _ h_le_hyp_3226 hb) hx1)
        have h_step_hyp_61294 : w (18 * a * x - 27 * b) ≤ 1 :=
          hsub _ _ (hmul _ _ (hmul _ _ h_step_hyp_24958 ha) hx1) (hmul _ _ h_step_hyp_13166 hb)
        have hy2 : w (y ^ 2) < 1 := by
          rw [map_pow]
          nlinarith [w.nonneg y]
        have hlt : w (4 * a ^ 3 + 27 * b ^ 2) < 1 := by
          rw [coreArithmeticDef_2274, sub_eq_add_neg]
          refine (hna _ _).trans_lt (max_lt ?_ ?_)
          · rw [map_mul]
            exact (mul_le_of_le_one_left (w.nonneg _) h_step_hyp_29826).trans_lt hflt
          · rw [map_neg_eq_map, map_mul]
            exact (mul_le_of_le_one_left (w.nonneg _) h_step_hyp_61294).trans_lt hy2
        linarith
      refine Or.inr ⟨?_, unit y hylt⟩
      rw [map_div₀, hf, complexAnalyticDef_38, div_one]

end Corollaries.Integral
