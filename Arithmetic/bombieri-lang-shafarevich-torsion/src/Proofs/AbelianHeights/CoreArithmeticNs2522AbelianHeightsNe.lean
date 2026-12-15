import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic538

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights CombinatoricsGraphNs334 Height Module

open private ArtinGaloisStruct552 log_height_finrank_eq_lem_36 from Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisStruct552

theorem abelian_heights_ne_zero_lem_286 {g N : ℕ} (hN : 2 * coreArithmeticDef_1530 g ≤ N) (h₄ : 4 ∣ N) : LogHeightFinrankMatrixStruct g N (coreArithmeticDef_538 g N) := by
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hN).ne'
  obtain ⟨S, _, X, r, t, hA, hr, decay, abs_le_lem_2164, s, n, hX⟩ :=
    combinatorics_graph_exists_lem_464 hN (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h₄))
  rintro L _ _ i Ω a y x w h ⟨α, -, hy⟩ ⟨β, -, hx⟩ ⟨γ, -, hw⟩
  obtain ⟨χ, hχ, ne⟩ := core_arithmetic_ne_zero_lem_420 core_arithmetic_eq_lem_21238 core_arithmetic_eq_lem_9618 hM h₄ h
  obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX (Ω, convex_measure_exists_lem_240 Ω a) h
  obtain ⟨d, -, d₁, d₂⟩ := norm_prod_le_of_matrix_lem (N := N) h a
  obtain ⟨K, _, _, f, j, η, hf, hη, core_arithmetic_eq_lem_15176⟩ :=
    ArtinGaloisStruct552 i (n := 2 * N ^ 2) (by positivity) (abs_ne_zero_lem_282 (g := g) (M := N))
  have card : Fintype.card (MatrixLinearNs1568 (Fin g) 2) + 7 * 4 ^ g = 8 * 4 ^ g := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have k := X.log_height_le_of_discr_finrank_lem hA (decay χ hχ) abs_le_lem_2164 (by exact_mod_cast hr) card K j (fun b => η b * f (y b)) (fun b => η b * f (x b))
    ((fun I => (∏ o, η (I o)) * f (w I)) ^ 4) s ξ hξ α (d * β) (n * (d ^ (g + 1) * γ) ^ 4)
    (e₁.trans (funext fun b => by
      have e : CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b) = α * i (y b) := congrFun hy b
      simp only [core_arithmetic_eq_lem_9660 h.1, e, Pi.smul_apply, Function.comp_apply, map_mul, hη, hf,
        smul_eq_mul]
      ring))
    (e₂.trans (funext fun b => by
      simp only [d₁, hx, Pi.smul_apply, Function.comp_apply, map_mul, hη, hf, smul_eq_mul]
      ring))
    (e₃.trans (funext fun I => by
      simp only [d₂, hw, Pi.smul_apply, Pi.pow_apply, Function.comp_apply, map_pow, map_mul, map_prod, hη, hf,
        smul_eq_mul]
      ring))
    fun o => by
      rw [e₁, core_arithmetic_eq_lem_9660 h.1]
      exact mul_ne_zero (matrix_linear_ne_zero_lem_362 _) (ne o)
  rw [logHeight_pow, log_height_finrank_eq_lem_36 f core_arithmetic_eq_lem_15176, log_height_finrank_eq_lem_36 f core_arithmetic_eq_lem_15176,
    log_height_finrank_eq_lem_36 f fun v I => by rw [map_prod, Finset.prod_eq_one fun o _ => core_arithmetic_eq_lem_15176 v _]] at k
  have h1 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  unfold coreArithmeticDef_538
  generalize abelianHeightsDef_44 (coreArithmeticDef_1312 (core_arithmetic_eq_lem_14880 g N) 8 (4 * (g + 1)) (4 ^ g)) = c at *
  have h4 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h5 : 0 ≤ logHeight y / finrank ℚ L := div_nonneg (logHeight_nonneg y) h1.le
  have core_arithmetic_eq_lem_23628 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [← div_le_div_iff_of_pos_right h1, add_div, add_div, mul_div_cancel_right₀ _ h1.ne', mul_div_assoc]
  push_cast at k
  generalize logHeight y / finrank ℚ L = Y at *
  generalize logHeight x / finrank ℚ L = Z at *
  generalize logHeight w / finrank ℚ L = W at *
  generalize (4 : ℝ) ^ g = E at *
  have h7 : 7 * E * Y + 4 * (g + 1) * E * Z ≤ 4 * E * W + c :=
    le_of_mul_le_mul_right (by linarith) h2
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * E by linarith)
  nlinarith [mul_nonneg h5 (zero_le_one.trans h4), mul_le_mul_of_nonneg_right h4 core_arithmetic_eq_lem_23628]

end CoreArithmeticNs2522
