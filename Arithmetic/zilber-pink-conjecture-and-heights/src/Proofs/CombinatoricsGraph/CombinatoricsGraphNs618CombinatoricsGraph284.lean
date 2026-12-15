module
public import Mathlib
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

namespace AnalyticZeroFree.CombinatoricsGraphNs230

theorem combinatorics_graph_prop_lem_284 {N h_ne_hyp_80 T T' β ε z Λ M complex_analytic_eq_lem_248 sumDef_148 MatrixLinearNs806 MatrixLinearNs2738 CoreArithmeticNs3092 submoduleDef_112 UniformBounds MatrixLinearNs642 IsCoreArithmeticLePred434 B₁ W b₁ b₂ h_step_hyp_13250 absDef_436 err E E' δ : ℝ}
    (hN : 1 ≤ N) (hn : 1 ≤ h_ne_hyp_80) (hT : 100 ≤ T) (hT' : 256 * T ^ 2 ≤ T')
    (hε : 0 ≤ ε) (hz : 0 ≤ z) (h_eq_hyp_6356 : z ≤ T) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (h0 : 0 ≤ submoduleDef_112 + UniformBounds + 2 * B₁ - 2 * b₂ + b₁ + W + (2 * E + E' + 60 * δ) * absDef_436)
    (h_mem_hyp_3324 : submoduleDef_112 ≤ N * complex_analytic_eq_lem_248 - N * MatrixLinearNs806 + N * h_ne_hyp_80 * (Λ * (β / T') + 100 * ε * √z * M) + MatrixLinearNs642)
    (h_step_hyp_6948 : UniformBounds ≤ N * sumDef_148 - N * MatrixLinearNs2738 + N * h_ne_hyp_80 * (Λ * (β / T') + 100 * ε * √z * M) + IsCoreArithmeticLePred434)
    (hp : b₁ - 2 * b₂ ≤ N * CoreArithmeticNs3092 + h_ne_hyp_80 * N * M * err + 2 * h_step_hyp_13250 * Λ)
    (hY : h_step_hyp_13250 ≤ 10 * T ^ 4 * (h_ne_hyp_80 * N)) (h_step_hyp_57022 : absDef_436 ≤ M * √(h_ne_hyp_80 * N * z))
    (hE : E = 2 * (ε + 1 / T') * √(h_ne_hyp_80 * N)) (h_exp_le_hyp_114 : E' = (T ^ 3)⁻¹ * √(h_ne_hyp_80 * N)) (hδ : δ = T'⁻¹)
    (h_sum_hyp_8 : err ≤ 1 / (4 * T)) (h_le_hyp_9626 : 20 * T ^ 4 * Λ ≤ β / 2) (hX : MatrixLinearNs642 + IsCoreArithmeticLePred434 + 2 * B₁ + W ≤ N * β / 2) :
    MatrixLinearNs806 + MatrixLinearNs2738 - CoreArithmeticNs3092 ≤ complex_analytic_eq_lem_248 + sumDef_148 + h_ne_hyp_80 * (Λ * (β / T) + 300 * ε * √z * M + M / T) + h_ne_hyp_80 * β := by
  have val_fld_2864 : 0 < T := by linarith
  have h_step_hyp_24714 : 0 < T' := by have : 0 < 256 * T ^ 2 := by positivity
                                       linarith
  have ha : 1 ≤ h_ne_hyp_80 * N := one_le_mul_of_one_le_of_one_le hn hN
  have ha0 : 0 ≤ h_ne_hyp_80 * N := by linarith
  set s := √(h_ne_hyp_80 * N) with hs
  have hss : s * s = h_ne_hyp_80 * N := Real.mul_self_sqrt ha0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsa : s ≤ h_ne_hyp_80 * N := by nlinarith only [hss, hs0, ha]
  have log_height_finrank_log_le_lem_8 : √(h_ne_hyp_80 * N * z) = s * √z := Real.sqrt_mul ha0 z
  have h_step_hyp_21172 : 0 ≤ √z := Real.sqrt_nonneg z
  have h_mem_hyp_532 : √z ≤ T := Real.sqrt_le_iff.mpr ⟨val_fld_2864.le, by nlinarith only [h_eq_hyp_6356, hT, hz]⟩
  have h_step_hyp_40776 : 0 ≤ 2 * E + E' + 60 * δ := by rw [hE, h_exp_le_hyp_114, hδ]; positivity
  have h1 : (2 * E + E' + 60 * δ) * absDef_436 ≤ (2 * E + E' + 60 * δ) * (M * √(h_ne_hyp_80 * N * z)) :=
    mul_le_mul_of_nonneg_left h_step_hyp_57022 h_step_hyp_40776
  have h_le_hyp_4054 : 60 * (s / T') ≤ 60 * ((h_ne_hyp_80 * N) / T') := by
    have := div_le_div_of_nonneg_right hsa h_step_hyp_24714.le
    linarith
  have h_ne_zero_hyp_434 : 0 ≤ M * √z := mul_nonneg hM h_step_hyp_21172
  have h2 : (2 * E + E' + 60 * δ) * (M * √(h_ne_hyp_80 * N * z)) ≤
      h_ne_hyp_80 * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by
    rw [hE, h_exp_le_hyp_114, hδ, log_height_finrank_log_le_lem_8]
    have e1 : (2 * (2 * (ε + 1 / T') * s) + (T ^ 3)⁻¹ * s + 60 * T'⁻¹) * (M * (s * √z)) =
        M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (s * s) + 60 * (s / T')) := by ring
    rw [e1, hss]
    calc M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (h_ne_hyp_80 * N) + 60 * (s / T'))
        ≤ M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (h_ne_hyp_80 * N) + 60 * ((h_ne_hyp_80 * N) / T')) :=
          mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_434
      _ = h_ne_hyp_80 * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by ring
  have h_le_hyp_7516 : 2 * h_step_hyp_13250 * Λ ≤ h_ne_hyp_80 * N * (β / 2) := by
    have h3 : 2 * h_step_hyp_13250 * Λ ≤ 2 * (10 * T ^ 4 * (h_ne_hyp_80 * N)) * Λ :=
      mul_le_mul_of_nonneg_right (by linarith) hΛ
    have h4 : 2 * (10 * T ^ 4 * (h_ne_hyp_80 * N)) * Λ = h_ne_hyp_80 * N * (20 * T ^ 4 * Λ) := by ring
    have h5 : h_ne_hyp_80 * N * (20 * T ^ 4 * Λ) ≤ h_ne_hyp_80 * N * (β / 2) := mul_le_mul_of_nonneg_left h_le_hyp_9626 ha0
    linarith
  have h_not_hyp_44 : N * β / 2 ≤ h_ne_hyp_80 * N * (β / 2) := by
    have : N * β / 2 = 1 * N * (β / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by linarith)) (by linarith)
  have hsum : N * (MatrixLinearNs806 + MatrixLinearNs2738 - CoreArithmeticNs3092) ≤ N * (complex_analytic_eq_lem_248 + sumDef_148) + N * h_ne_hyp_80 * (2 * (Λ * (β / T')) +
      M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) + h_ne_hyp_80 * N * β := by
    have h_le_hyp_9524 : h_ne_hyp_80 * N * M * err = N * h_ne_hyp_80 * (M * err) := by ring
    have hM2 : h_ne_hyp_80 * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        N * h_ne_hyp_80 * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have matrix_linear_eq_lem_5150 : N * h_ne_hyp_80 * (2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) =
        2 * (N * h_ne_hyp_80 * (Λ * (β / T') + 100 * ε * √z * M)) + N * h_ne_hyp_80 * (M * err) +
          N * h_ne_hyp_80 * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have hnb : h_ne_hyp_80 * N * β = h_ne_hyp_80 * N * (β / 2) + h_ne_hyp_80 * N * (β / 2) := by ring
    rw [matrix_linear_eq_lem_5150, hnb]
    linarith [h0, h_mem_hyp_3324, h_step_hyp_6948, hp, h1, h2, h_le_hyp_7516, hX, h_not_hyp_44, h_le_hyp_9524, hM2]
  have h_step_hyp_47926 : 2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) ≤
      Λ * (β / T) + 300 * ε * √z * M + M / T := by
    have h_step_hyp_26376 : T ≤ T ^ 2 := by nlinarith only [hT]
    have hb1 : β / T' ≤ β / (2 * T) := div_le_div_of_nonneg_left hβ (by positivity) (by linarith)
    have hb2 : 2 * (Λ * (β / T')) ≤ Λ * (β / T) := by
      have : β / (2 * T) = β / T / 2 := by field_simp
      have h' := mul_le_mul_of_nonneg_left hb1 hΛ
      rw [this] at h'
      linarith
    have polynomial_rings_eq_lem_774 : √z * (64 / T') ≤ 1 / (4 * T) := by
      have : 64 / T' ≤ 64 / (256 * T ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hT'
      have h_le_hyp_118 : 64 / (256 * T ^ 2) = 1 / (4 * T) / T := by field_simp; ring
      calc √z * (64 / T') ≤ T * (64 / (256 * T ^ 2)) := mul_le_mul h_mem_hyp_532 this (by positivity) val_fld_2864.le
        _ = 1 / (4 * T) := by rw [h_le_hyp_118]; field_simp
    have norm_le_lem_540 : √z * (T ^ 3)⁻¹ ≤ 1 / (4 * T) := by
      have h3 : √z * (T ^ 3)⁻¹ ≤ T * (T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right h_mem_hyp_532 (by positivity)
      have h4 : T * (T ^ 3)⁻¹ = 1 / T / T := by field_simp
      have h5 : 1 / T / T ≤ 1 / (4 * T) := by
        rw [div_div, one_div_le_one_div (by positivity) (by positivity)]; nlinarith only [hT]
      linarith
    have hq : err + √z * (64 / T' + (T ^ 3)⁻¹) ≤ 1 / T := by
      have : 1 / T = 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) := by field_simp; ring
      have : 0 < 1 / (4 * T) := by positivity
      linarith
    have hMq : M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) ≤ M * (1 / T) := mul_le_mul_of_nonneg_left hq hM
    have h_le_hyp_3812 : 0 ≤ ε * √z * M := by positivity
    have e2 : M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        204 * (ε * √z * M) + M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) := by ring
    have matrix_linear_eq_lem_9940 : M / T = M * (1 / T) := by ring
    rw [e2, matrix_linear_eq_lem_9940]
    linarith
  have val_fld_4070 : 0 < N := by linarith
  have hfin : N * (MatrixLinearNs806 + MatrixLinearNs2738 - CoreArithmeticNs3092) ≤ N * (complex_analytic_eq_lem_248 + sumDef_148 + h_ne_hyp_80 * (Λ * (β / T) + 300 * ε * √z * M + M / T) + h_ne_hyp_80 * β) := by
    have := mul_le_mul_of_nonneg_left h_step_hyp_47926 (by positivity : (0 : ℝ) ≤ N * h_ne_hyp_80)
    linarith
  exact le_of_mul_le_mul_left hfin val_fld_4070

theorem combinatorics_graph_prop_of_log_lem_2 {T T' N R β G G₁ h_ne_hyp_80 z r : ℝ} {mvpoly_poly_coeff_le_lem_92 c : ℕ} (hT : 100 ≤ T) (hT' : T' = T ^ 20)
    (hN1 : 1 ≤ N) (hN2 : N ≤ T' ^ mvpoly_poly_coeff_le_lem_92 + 1) (hR : 1 ≤ R) (h_le_hyp_12520 : R ^ c ≤ β) (h_mem_hyp_1064 : T ^ c ≤ β)
    (hc : 200 * (mvpoly_poly_coeff_le_lem_92 + 3) * (mvpoly_poly_coeff_le_lem_92 + 3) ≤ c) (h_ne_zero_hyp_1506 : 0 ≤ Real.log (β * G)) (hG : Real.log (β * G) ≤ 2 * T')
    (h_log_le_hyp_108 : 0 ≤ Real.log (β * G₁)) (hG₁ : Real.log (β * G₁) ≤ 2 * T') (core_arithmetic_le_lem_1142 : 0 ≤ h_ne_hyp_80) (hn : h_ne_hyp_80 ≤ T)
    (h_step_hyp_21172 : 0 ≤ z) (h_eq_hyp_6356 : z ≤ T) (hr0 : 0 ≤ r) (hr : r ≤ 2 * T ^ 3) :
    (N * R * T' * Real.log (β * G₁)) ^ mvpoly_poly_coeff_le_lem_92 + (N * R * T' * Real.log (β * G)) ^ mvpoly_poly_coeff_le_lem_92 +
        2 * (r * (2000 * (√(h_ne_hyp_80 * N * z) + 2))) +
        10 ^ 6 * (N * R * T') ^ (mvpoly_poly_coeff_le_lem_92 + 2) * Real.log (100 * (N * R * T') ^ (mvpoly_poly_coeff_le_lem_92 + 2) / T'⁻¹) ≤ N * β / 2 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_5458 : T ^ 5 ≤ T' := by rw [hT']; exact pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_step_hyp_59430 : T ≤ T' := by rw [hT']; exact le_self_pow₀ val_fld_5822 (by norm_num)
  have h_step_hyp_49958 : (1 : ℝ) ≤ T' := by linarith
  set Q := N * R * T' with hQ
  have h_le_hyp_11796 : 1 ≤ N * R := one_le_mul_of_one_le_of_one_le hN1 hR
  have h_le_hyp_11848 : T' ≤ Q := by rw [hQ]; nlinarith only [h_le_hyp_11796, h_step_hyp_49958]
  have h_ne_zero_hyp_118 : N ≤ Q := by
    rw [hQ]
    have : N ≤ N * R := le_mul_of_one_le_right (by linarith) hR
    nlinarith only [this, h_step_hyp_49958, h_le_hyp_11796]
  have h_step_hyp_9322 : 1 ≤ Q := by linarith
  have h_ne_zero_hyp_604 : 0 ≤ Q := by linarith
  set m := 3 * mvpoly_poly_coeff_le_lem_92 + 5 with hm
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, k ≤ m → Q ^ k ≤ Q ^ m := fun k hk => pow_le_pow_right₀ h_step_hyp_9322 hk
  have hX : ∀ G' : ℝ, 0 ≤ Real.log (β * G') → Real.log (β * G') ≤ 2 * T' →
      (N * R * T' * Real.log (β * G')) ^ mvpoly_poly_coeff_le_lem_92 ≤ Q ^ m := by
    intro G' h0 h1
    have hb : N * R * T' * Real.log (β * G') ≤ Q ^ 3 := by
      have h2 : 2 * T' ≤ Q ^ 2 := by
        calc 2 * T' ≤ T' * T' := by nlinarith only [h_step_hyp_59430, hT]
          _ ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul h_le_hyp_11848 h_le_hyp_11848 (by linarith) h_ne_zero_hyp_604
      calc N * R * T' * Real.log (β * G') ≤ Q * (2 * T') := mul_le_mul_of_nonneg_left h1 h_ne_zero_hyp_604
        _ ≤ Q * Q ^ 2 := mul_le_mul_of_nonneg_left h2 h_ne_zero_hyp_604
        _ = Q ^ 3 := by ring
    calc (N * R * T' * Real.log (β * G')) ^ mvpoly_poly_coeff_le_lem_92 ≤ (Q ^ 3) ^ mvpoly_poly_coeff_le_lem_92 := pow_le_pow_left₀ (by positivity) hb mvpoly_poly_coeff_le_lem_92
      _ = Q ^ (3 * mvpoly_poly_coeff_le_lem_92) := by rw [← pow_mul]
      _ ≤ Q ^ m := deriv_coeff_nat_deg_le_lem_6 _ (by omega)
  have h_step_hyp_31534 := hX G₁ h_log_le_hyp_108 hG₁
  have hXB := hX G h_ne_zero_hyp_1506 hG
  have hB : 2 * (r * (2000 * (√(h_ne_hyp_80 * N * z) + 2))) ≤ 32000 * Q ^ m := by
    have hx0 : 0 ≤ h_ne_hyp_80 * N * z := by positivity
    have hsq : √(h_ne_hyp_80 * N * z) ≤ h_ne_hyp_80 * N * z + 1 := by
      rw [Real.sqrt_le_left] <;> nlinarith [hx0]
    have hnz : h_ne_hyp_80 * z ≤ T ^ 2 := by nlinarith
    have h1 : h_ne_hyp_80 * N * z ≤ T ^ 2 * N := by nlinarith
    have h2 : √(h_ne_hyp_80 * N * z) + 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have h3 : 2 * (r * (2000 * (√(h_ne_hyp_80 * N * z) + 2))) ≤ 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) := by
      have : 0 ≤ √(h_ne_hyp_80 * N * z) + 2 := by positivity
      gcongr
    have h4 : 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) = 32000 * (T ^ 5 * N) := by ring
    have h5 : T ^ 5 * N ≤ Q * Q := mul_le_mul (val_fld_5458.trans h_le_hyp_11848) h_ne_zero_hyp_118 (by linarith) h_ne_zero_hyp_604
    have core_arithmetic_eq_lem_23628 : Q * Q ≤ Q ^ m := by rw [← sq]; exact deriv_coeff_nat_deg_le_lem_6 2 (by omega)
    linarith
  have hW : 10 ^ 6 * Q ^ (mvpoly_poly_coeff_le_lem_92 + 2) * Real.log (100 * Q ^ (mvpoly_poly_coeff_le_lem_92 + 2) / T'⁻¹) ≤ 10 ^ 8 * Q ^ m := by
    have hl : Real.log (100 * Q ^ (mvpoly_poly_coeff_le_lem_92 + 2) / T'⁻¹) ≤ 100 * Q ^ (mvpoly_poly_coeff_le_lem_92 + 3) := by
      rw [div_inv_eq_mul]
      have hpos : 0 ≤ 100 * Q ^ (mvpoly_poly_coeff_le_lem_92 + 2) * T' := by positivity
      calc Real.log (100 * Q ^ (mvpoly_poly_coeff_le_lem_92 + 2) * T') ≤ 100 * Q ^ (mvpoly_poly_coeff_le_lem_92 + 2) * T' := Real.log_le_self hpos
        _ ≤ 100 * Q ^ (mvpoly_poly_coeff_le_lem_92 + 2) * Q := mul_le_mul_of_nonneg_left h_le_hyp_11848 (by positivity)
        _ = 100 * Q ^ (mvpoly_poly_coeff_le_lem_92 + 3) := by ring
    calc 10 ^ 6 * Q ^ (mvpoly_poly_coeff_le_lem_92 + 2) * Real.log (100 * Q ^ (mvpoly_poly_coeff_le_lem_92 + 2) / T'⁻¹)
        ≤ 10 ^ 6 * Q ^ (mvpoly_poly_coeff_le_lem_92 + 2) * (100 * Q ^ (mvpoly_poly_coeff_le_lem_92 + 3)) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 10 ^ 8 * Q ^ (2 * mvpoly_poly_coeff_le_lem_92 + 5) := by ring
      _ ≤ 10 ^ 8 * Q ^ m := mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6 _ (by omega)) (by norm_num)
  have hQb : Q ≤ 2 * R * T ^ (20 * mvpoly_poly_coeff_le_lem_92 + 20) := by
    have h1 : Q ≤ (T' ^ mvpoly_poly_coeff_le_lem_92 + 1) * R * T' := by
      rw [hQ]; gcongr
    have h2 : (T' ^ mvpoly_poly_coeff_le_lem_92 + 1) * R * T' ≤ 2 * R * T' ^ (mvpoly_poly_coeff_le_lem_92 + 1) := by
      have : 1 ≤ T' ^ mvpoly_poly_coeff_le_lem_92 := one_le_pow₀ h_step_hyp_49958
      have e : 2 * R * T' ^ (mvpoly_poly_coeff_le_lem_92 + 1) = (T' ^ mvpoly_poly_coeff_le_lem_92 + T' ^ mvpoly_poly_coeff_le_lem_92) * R * T' := by ring
      rw [e]; gcongr
    have e2 : T' ^ (mvpoly_poly_coeff_le_lem_92 + 1) = T ^ (20 * mvpoly_poly_coeff_le_lem_92 + 20) := by rw [hT', ← pow_mul]; ring_nf
    linarith [e2 ▸ h2]
  set a := 5 + m + (20 * mvpoly_poly_coeff_le_lem_92 + 20) * m with ha
  have h_eq_hyp_5318 : 2 * 10 ^ 9 * Q ^ m ≤ T ^ a * R ^ m := by
    have h1 : Q ^ m ≤ (2 * R * T ^ (20 * mvpoly_poly_coeff_le_lem_92 + 20)) ^ m := pow_le_pow_left₀ h_ne_zero_hyp_604 hQb m
    have h2 : (2 * R * T ^ (20 * mvpoly_poly_coeff_le_lem_92 + 20)) ^ m = 2 ^ m * R ^ m * T ^ ((20 * mvpoly_poly_coeff_le_lem_92 + 20) * m) := by
      rw [mul_pow, mul_pow, ← pow_mul]
    have h3 : (2 : ℝ) ^ m ≤ T ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
    have h4 : (2 * 10 ^ 9 : ℝ) ≤ T ^ 5 := by
      calc (2 * 10 ^ 9 : ℝ) ≤ 100 ^ 5 := by norm_num
        _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
    have e : T ^ a = T ^ 5 * T ^ m * T ^ ((20 * mvpoly_poly_coeff_le_lem_92 + 20) * m) := by rw [ha, pow_add, pow_add]
    rw [e]
    calc 2 * 10 ^ 9 * Q ^ m ≤ 2 * 10 ^ 9 * (2 ^ m * R ^ m * T ^ ((20 * mvpoly_poly_coeff_le_lem_92 + 20) * m)) := by
          rw [← h2]; gcongr
      _ ≤ T ^ 5 * (T ^ m * R ^ m * T ^ ((20 * mvpoly_poly_coeff_le_lem_92 + 20) * m)) := by gcongr
      _ = T ^ 5 * T ^ m * T ^ ((20 * mvpoly_poly_coeff_le_lem_92 + 20) * m) * R ^ m := by ring
  have hab : 2 * a ≤ c ∧ 2 * m ≤ c := by
    constructor <;> nlinarith [hc]
  have h_le_hyp_1730 : (T ^ a * R ^ m) ^ 2 ≤ β ^ 2 := by
    have h1 : (T ^ a * R ^ m) ^ 2 = T ^ (2 * a) * R ^ (2 * m) := by ring
    rw [h1, sq β]
    exact mul_le_mul ((pow_le_pow_right₀ val_fld_5822 hab.1).trans h_mem_hyp_1064) ((pow_le_pow_right₀ hR hab.2).trans h_le_hyp_12520)
      (by positivity) (le_trans (by positivity) h_mem_hyp_1064)
  have h_ne_zero_hyp_1696 : 0 ≤ β := le_trans (by positivity) h_mem_hyp_1064
  have h_mem_hyp_1328 : T ^ a * R ^ m ≤ β := (pow_le_pow_iff_left₀ (by positivity) h_ne_zero_hyp_1696 two_ne_zero).mp h_le_hyp_1730
  have h_ne_zero_hyp_1606 : 0 ≤ Q ^ m := by positivity
  have h_not_hyp_44 : β ≤ N * β := le_mul_of_one_le_left h_ne_zero_hyp_1696 hN1
  linarith

theorem combinatorics_graph_prop_of_log_prime_lem_8 {σ : Type} [Fintype σ] [Nonempty σ] {Ps : Finset Nat.Primes} {N mvpoly_poly_coeff_le_lem_92 c : ℕ}
    {cont_mem_lem_4 matrix_linear_eq_of_cont_lem_18 s : σ → Nat.Primes → ℝ} {val_fld_2002 : Nat.Primes → ℝ}
    {T T' β ε z R complex_analytic_eq_lem_248 sumDef_148 r b₁ b₂ absDef_436 h_step_hyp_13250 : ℝ} {sc' val_fld_582 : CoreArithmeticNs3364}
    (hT : 100 ≤ T) (hT' : T' = T ^ 20) (h_step_hyp_44056 : T' ^ mvpoly_poly_coeff_le_lem_92 ≤ N) (hN2 : (N : ℝ) ≤ T' ^ mvpoly_poly_coeff_le_lem_92 + 1) (hR : 1 ≤ R)
    (h_le_hyp_12520 : R ^ c ≤ β) (h_mem_hyp_1064 : T ^ c ≤ β) (hc : 200 * (mvpoly_poly_coeff_le_lem_92 + 3) * (mvpoly_poly_coeff_le_lem_92 + 3) ≤ c)
    (h_le_hyp_2972 : 1 ≤ β) (h_log_le_hyp_372 : Real.log β ≤ T) (h_step_hyp_35390 : sc'.T = T') (h_step_hyp_35096 : val_fld_582.T = T')
    (h_step_hyp_59844 : (Fintype.card σ : ℝ) ≤ T) (h_step_hyp_21172 : 0 ≤ z) (h_eq_hyp_6356 : z ≤ T) (hε : 0 ≤ ε) (hr1 : 1 ≤ r)
    (hr : r ≤ 2 * T ^ 3) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T) (h_le_hyp_4212 : ∀ P, 0 ≤ val_fld_2002 P)
    (h0 : 0 ≤ N * (complex_analytic_eq_lem_248 - ∑ P ∈ Ps, Real.log P * ∑ α, (cont_mem_lem_4 α P - β / T' - 100 * ε * val_fld_2002 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * val_fld_582.G)) ^ mvpoly_poly_coeff_le_lem_92 +
      (N * (sumDef_148 - ∑ P ∈ Ps, Real.log P * ∑ α, (matrix_linear_eq_of_cont_lem_18 α P - β / T' - 100 * ε * val_fld_2002 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ mvpoly_poly_coeff_le_lem_92) +
      2 * (r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2))) - 2 * b₂ + b₁ +
      10 ^ 6 * (N * R * T') ^ (mvpoly_poly_coeff_le_lem_92 + 2) * Real.log (100 * (N * R * T') ^ (mvpoly_poly_coeff_le_lem_92 + 2) / T'⁻¹) +
      (2 * (2 * (ε + 1 / T') * Real.sqrt (Fintype.card σ * N)) +
        (T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) + 60 * T'⁻¹) * absDef_436)
    (hp : b₁ - 2 * b₂ ≤ ∑ P ∈ Ps, Real.log P *
      (∑ IsCoreArithmeticLePred110 : σ × Fin N, s IsCoreArithmeticLePred110.1 P * Real.log P + val_fld_2002 P * (Fintype.card (σ × Fin N) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * coreArithmeticDef_620 (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * h_step_hyp_13250))
    (hY : h_step_hyp_13250 ≤ 10 * T ^ 4 * (Fintype.card σ * N))
    (h_sum_hyp_8 : 3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
      ((T ^ 20)⁻¹ + 2 * coreArithmeticDef_620 (2 * (T ^ 40)⁻¹) (2 * T)) ≤ 1 / (4 * T))
    (h_step_hyp_6306 : ∑ P ∈ Ps, Real.log P ≤ 2 * T ^ 2)
    (h_step_hyp_57022 : absDef_436 ≤ ∑ P ∈ Ps, Real.log P * (val_fld_2002 P * Real.sqrt (Fintype.card (σ × Fin N) * z))) :
    ∑ P ∈ Ps, Real.log P * ∑ α, (cont_mem_lem_4 α P + matrix_linear_eq_of_cont_lem_18 α P - s α P * Real.log P) ≤
      complex_analytic_eq_lem_248 + sumDef_148 + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
        (β / T + 300 * ε * val_fld_2002 P * Real.sqrt z + val_fld_2002 P / T) + Fintype.card σ * β := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_step_hyp_49958 : (1 : ℝ) ≤ T' := by rw [hT']; exact one_le_pow₀ val_fld_5822
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_step_hyp_49958) h_step_hyp_44056
  have hn : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_le_hyp_14720 : 256 * T ^ 2 ≤ T' := by
    rw [hT']
    have h_step_hyp_41014 : (256 : ℝ) ≤ T ^ 18 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 18)
    have e : T ^ 20 = T ^ 18 * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right h_step_hyp_41014 (by positivity)
  have hβ : 0 ≤ β := le_trans (by positivity) h_mem_hyp_1064
  have h_log_le_hyp_998 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hΛ : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => h_log_le_hyp_998 P
  have hM : 0 ≤ ∑ P ∈ Ps, Real.log P * val_fld_2002 P := Finset.sum_nonneg fun P _ => mul_nonneg (h_log_le_hyp_998 P) (h_le_hyp_4212 P)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_sum_hyp_348 : ∀ g' : σ → Nat.Primes → ℝ, ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * val_fld_2002 P * Real.sqrt z) =
      ∑ P ∈ Ps, Real.log P * ∑ α, g' α P - Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * val_fld_2002 P) := by
    intro g'
    calc ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * val_fld_2002 P * Real.sqrt z)
        = ∑ P ∈ Ps, (Real.log P * ∑ α, g' α P - Fintype.card σ * (Real.log P * (β / T') +
            100 * ε * Real.sqrt z * (Real.log P * val_fld_2002 P))) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
  have h_mem_hyp_3324 : (N : ℝ) * (complex_analytic_eq_lem_248 - ∑ P ∈ Ps, Real.log P * ∑ α, (cont_mem_lem_4 α P - β / T' - 100 * ε * val_fld_2002 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * val_fld_582.G)) ^ mvpoly_poly_coeff_le_lem_92 ≤
      N * complex_analytic_eq_lem_248 - N * ∑ P ∈ Ps, Real.log P * ∑ α, cont_mem_lem_4 α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * val_fld_2002 P) + (N * R * T' * Real.log (β * val_fld_582.G)) ^ mvpoly_poly_coeff_le_lem_92 := by
    rw [h_sum_hyp_348 cont_mem_lem_4]; ring_nf; exact le_rfl
  have h_step_hyp_6948 : (N : ℝ) * (sumDef_148 - ∑ P ∈ Ps, Real.log P * ∑ α, (matrix_linear_eq_of_cont_lem_18 α P - β / T' - 100 * ε * val_fld_2002 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ mvpoly_poly_coeff_le_lem_92 ≤
      N * sumDef_148 - N * ∑ P ∈ Ps, Real.log P * ∑ α, matrix_linear_eq_of_cont_lem_18 α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * val_fld_2002 P) + (N * R * T' * Real.log (β * sc'.G)) ^ mvpoly_poly_coeff_le_lem_92 := by
    rw [h_sum_hyp_348 matrix_linear_eq_of_cont_lem_18]; ring_nf; exact le_rfl
  have hp' : b₁ - 2 * b₂ ≤ N * ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P +
      Fintype.card σ * N * (∑ P ∈ Ps, Real.log P * val_fld_2002 P) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * coreArithmeticDef_620 (2 * (T ^ 40)⁻¹) (2 * T))) + 2 * h_step_hyp_13250 * ∑ P ∈ Ps, Real.log P := by
    refine le_trans hp (le_of_eq ?_)
    have h_le_hyp_916 : ∀ P : Nat.Primes, ∑ IsCoreArithmeticLePred110 : σ × Fin N, s IsCoreArithmeticLePred110.1 P * Real.log P =
        N * ∑ α, s α P * Real.log P := by
      intro P
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ P ∈ Ps, Real.log P * (∑ IsCoreArithmeticLePred110 : σ × Fin N, s IsCoreArithmeticLePred110.1 P * Real.log P + val_fld_2002 P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * coreArithmeticDef_620 (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * h_step_hyp_13250)
        = ∑ P ∈ Ps, ((N : ℝ) * (Real.log P * ∑ α, s α P * Real.log P) +
            Fintype.card σ * N * (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) +
              10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) * ((T ^ 20)⁻¹ + 2 * coreArithmeticDef_620 (2 * (T ^ 40)⁻¹) (2 * T))) *
              (Real.log P * val_fld_2002 P) + 2 * h_step_hyp_13250 * Real.log P) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [h_le_hyp_916 P, hcard]
          ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
          ring
  have h_step_hyp_10166 : absDef_436 ≤ (∑ P ∈ Ps, Real.log P * val_fld_2002 P) * Real.sqrt (Fintype.card σ * N * z) := by
    refine le_trans h_step_hyp_57022 (le_of_eq ?_)
    rw [hcard, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  have h_le_hyp_9626 : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ β / 2 := by
    have h1 := h_step_hyp_6306
    have h_le_hyp_11080 : 7 ≤ c := le_trans (by nlinarith only [Nat.zero_le mvpoly_poly_coeff_le_lem_92]) hc
    have h7 : T ^ 7 ≤ β := le_trans (pow_le_pow_right₀ val_fld_5822 h_le_hyp_11080) h_mem_hyp_1064
    have h2 : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ 20 * T ^ 4 * (2 * T ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 40 * T ^ 6 ≤ T ^ 7 / 2 := by
      have e : T ^ 7 = T * T ^ 6 := by ring
      have core_arithmetic_eq_lem_23628 : 0 < T ^ 6 := by positivity
      rw [e]; nlinarith only [core_arithmetic_eq_lem_23628, hT]
    linarith
  have h_eq_hyp_696 : ∀ val_fld_3164 : CoreArithmeticNs3364, val_fld_3164.T = T' → 0 ≤ Real.log (β * val_fld_3164.G) ∧ Real.log (β * val_fld_3164.G) ≤ 2 * T' := by
    intro val_fld_3164 hs
    have val_fld_2938 : 1 ≤ val_fld_3164.G := by linarith [val_fld_3164.artin_galois_le_lem_1846, val_fld_3164.polynomial_rings_le_lem_1844]
    refine ⟨Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_2938), ?_⟩
    rw [Real.log_mul (by linarith) (by linarith)]
    have he1 : val_fld_3164.e ≤ 1 := le_trans val_fld_3164.tot_deg_le_lem_36 (by rw [div_le_one (by linarith [val_fld_3164.artin_galois_le_lem_1846])]; linarith [val_fld_3164.artin_galois_le_lem_1846])
    have h_step_hyp_26470 : Real.log val_fld_3164.G ≤ Real.log (val_fld_3164.G / val_fld_3164.e) :=
      Real.log_le_log (by linarith) (le_div_self (by linarith) val_fld_3164.polynomial_rings_lt_lem_40 he1)
    have hTT' : T ≤ T' := by rw [hT']; exact le_self_pow₀ val_fld_5822 (by norm_num)
    linarith [val_fld_3164.log_le_lem_1354]
  have hX := combinatorics_graph_prop_of_log_lem_2 (N := (N : ℝ)) (h_ne_hyp_80 := (Fintype.card σ : ℝ)) hT hT' hN hN2 hR h_le_hyp_12520 h_mem_hyp_1064 hc (h_eq_hyp_696 sc' h_step_hyp_35390).1
    (h_eq_hyp_696 sc' h_step_hyp_35390).2 (h_eq_hyp_696 val_fld_582 h_step_hyp_35096).1 (h_eq_hyp_696 val_fld_582 h_step_hyp_35096).2 (by positivity) h_step_hyp_59844 h_step_hyp_21172 h_eq_hyp_6356 (by linarith) hr
  have hfin := combinatorics_graph_prop_lem_284 hN hn hT h_le_hyp_14720 hε h_step_hyp_21172 h_eq_hyp_6356 hΛ hM hβ h0 h_mem_hyp_3324 h_step_hyp_6948 hp' hY h_step_hyp_10166 rfl rfl rfl
    h_sum_hyp_8 h_le_hyp_9626 hX
  have eL : ∑ P ∈ Ps, Real.log P * ∑ α, (cont_mem_lem_4 α P + matrix_linear_eq_of_cont_lem_18 α P - s α P * Real.log P) =
      ∑ P ∈ Ps, Real.log P * ∑ α, cont_mem_lem_4 α P + ∑ P ∈ Ps, Real.log P * ∑ α, matrix_linear_eq_of_cont_lem_18 α P -
        ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have coreArithmeticDef_1016 : ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * val_fld_2002 P * Real.sqrt z + val_fld_2002 P / T) =
      (∑ P ∈ Ps, Real.log P) * (β / T) + 300 * ε * Real.sqrt z * (∑ P ∈ Ps, Real.log P * val_fld_2002 P) +
        (∑ P ∈ Ps, Real.log P * val_fld_2002 P) / T := by
    calc ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * val_fld_2002 P * Real.sqrt z + val_fld_2002 P / T)
        = ∑ P ∈ Ps, (Real.log P * (β / T) + 300 * ε * Real.sqrt z * (Real.log P * val_fld_2002 P) +
            Real.log P * val_fld_2002 P / T) := Finset.sum_congr rfl fun P _ => by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            ← Finset.sum_div]
  rw [eL, coreArithmeticDef_1016]
  exact hfin

end AnalyticZeroFree.CombinatoricsGraphNs230
