module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3330


theorem core_arithmetic_prop_lem_3120 {G A ρ o artinGaloisDef_1328 θ e κ c : ℝ} (hG : 7 ≤ G) (hA : 1 ≤ A) (h_subset_hyp_140 : A ≤ G) (hρ : 2 ≤ ρ)
    (h_le_hyp_6354 : ρ ≤ G) (ho : 0 < o) (h_le_hyp_10586 : G⁻¹ ≤ o) (h_le_hyp_4350 : o ≤ ρ⁻¹) (prop_fld_2202 : 100 ≤ artinGaloisDef_1328) (hθ : 0 < θ)
    (h_lt_hyp_2 : θ ≤ ρ) (h_eq_hyp_26 : θ ≤ 4 * artinGaloisDef_1328 * o) (he : 0 ≤ e) (hκ : 0 ≤ κ)
    (hX : e + 2 * κ ≤ ((200 * G ^ 9)⁻¹) ^ 4) (hc : 300 ≤ c) :
    let t := G ^ 6; let r := 2 * G ^ 2; let r' := 4 * G ^ 7; let ε := (100 * G ^ 3)⁻¹
    let γ := c * artinGaloisDef_1328 * ρ ^ 2 * o
    (A * ρ) ^ 2 / (2 * t) + (e + κ) + 8 * A * ρ * θ ≤ A * γ ∧
    r * √(2 * (e + κ)) + ε + A * θ * (10 * ρ + 5 * θ) ≤ A * γ ∧
    2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) + A * θ * (10 * ρ + 5 * θ) ≤ A * γ ∧
    (A * (ρ + θ) + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (r + 2 * (ρ + θ)) * √(2 * (e + κ)) + A * θ * (20 * ρ + 10 * θ) ≤ A * γ ∧
    2 * ρ * (e + 2 * θ) ≤ γ ∧
    2 * ρ * ((ρ + θ + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (r + 2 * (ρ + θ)) * √(2 * (e + κ)) + 10 * θ * (ρ + θ + 1)) ≤ γ := by
  intro t r r' ε γ
  have ht : t = G ^ 6 := rfl
  have hr : r = 2 * G ^ 2 := rfl
  have hr' : r' = 4 * G ^ 7 := rfl
  have hε : ε = (100 * G ^ 3)⁻¹ := rfl
  have hγ : γ = c * artinGaloisDef_1328 * ρ ^ 2 * o := rfl
  clear_value t r r' ε γ
  subst ht hr hr' hε hγ
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have h_ne_zero_hyp_1368 : 0 < A := by linarith
  have h_lt_hyp_894 : 0 < ρ := by linarith
  have h_step_hyp_40126 : 0 < artinGaloisDef_1328 := by linarith
  have h_le_hyp_9408 : θ ≤ G := h_lt_hyp_2.trans h_le_hyp_6354
  have val_fld_5570 : 0 < 2 * G ^ 6 := by have := pow_pos h_ne_zero_hyp_1506 6; linarith
  have h7 : 1 ≤ G ^ 7 := one_le_pow₀ (by linarith)
  have h_step_hyp_40434 : 7 * G ≤ G ^ 2 := by linarith [mul_le_mul_of_nonneg_right hG h_ne_zero_hyp_1506.le]
  obtain ⟨u, h_step_hyp_42056⟩ : ∃ u : ℝ, u = G⁻¹ := ⟨_, rfl⟩
  rw [← h_step_hyp_42056] at h_le_hyp_10586
  have hu0 : 0 < u := by rw [h_step_hyp_42056]; exact inv_pos.mpr h_ne_zero_hyp_1506
  have hu : G * u = 1 := by rw [h_step_hyp_42056]; exact mul_inv_cancel₀ h_ne_zero_hyp_1506.ne'
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, (G * u) ^ n = 1 := fun n => by rw [hu, one_pow]
  have h_mvpoly_poly_eq_hyp_52 : 7 * u ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hG hu0.le]
  have hu1 : u ≤ 1 := by linarith
  have hu2 : u ^ 2 ≤ u := by linarith [mul_le_mul_of_nonneg_left hu1 hu0.le]
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_eq_hyp_5174 : 0 < u ^ 3 := pow_pos hu0 3
  have h_step_hyp_62856 : (100 * G ^ 3)⁻¹ = u ^ 3 / 100 := by rw [h_step_hyp_42056]; ring
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = u ^ 9 / 200 := ⟨_, rfl⟩
  have h_exp_hyp_160 : (200 * G ^ 9)⁻¹ = δ := by rw [hδ, h_step_hyp_42056]; ring
  rw [h_exp_hyp_160] at hX
  have prop_fld_1244 : 0 < δ := by rw [hδ]; exact div_pos (pow_pos hu0 9) (by norm_num)
  have hδ1 : δ ≤ 1 := by
    have := pow_le_one₀ (n := 9) hu0.le hu1
    rw [hδ]; linarith
  have h_le_hyp_8266 : δ ≤ u ^ 2 := by
    have := pow_le_pow_of_le_one hu0.le hu1 (by norm_num : 2 ≤ 9)
    rw [hδ]; linarith [pow_pos hu0 9]
  have hδ2 : δ ^ 2 ≤ δ := by linarith [mul_le_mul_of_nonneg_left hδ1 prop_fld_1244.le]
  have h_le_hyp_12628 : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one prop_fld_1244.le hδ1 (by norm_num)
  have h_step_hyp_61424 : 0 ≤ e + 2 * κ := by linarith
  have h_le_hyp_10272 : e + 2 * κ ≤ δ ^ 2 := hX.trans h_le_hyp_12628
  have h_step_hyp_1788 : G * δ = u ^ 8 / 200 := by rw [hδ]; linear_combination u ^ 8 / 200 * deriv_coeff_nat_deg_le_lem_6 1
  have h_step_hyp_53040 : G ^ 2 * δ = u ^ 7 / 200 := by rw [hδ]; linear_combination u ^ 7 / 200 * deriv_coeff_nat_deg_le_lem_6 2
  have h_step_hyp_7612 : G ^ 6 * δ = u ^ 3 / 200 := by rw [hδ]; linear_combination u ^ 3 / 200 * deriv_coeff_nat_deg_le_lem_6 6
  have h_step_hyp_63412 : G ^ 7 * δ = u ^ 2 / 200 := by rw [hδ]; linear_combination u ^ 2 / 200 * deriv_coeff_nat_deg_le_lem_6 7
  have h_le_hyp_9848 : u ^ 7 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_le_hyp_5798 : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hS0 : 0 ≤ √(2 * (e + κ)) := Real.sqrt_nonneg _
  have h_step_hyp_14068 : 0 ≤ √(e + 2 * κ) := Real.sqrt_nonneg _
  have hR : √(e + 2 * κ) ≤ δ :=
    calc √(e + 2 * κ) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt h_le_hyp_10272
      _ = δ := Real.sqrt_sq prop_fld_1244.le
  have hS : √(2 * (e + κ)) ≤ 2 * δ :=
    calc √(2 * (e + κ)) ≤ √((2 * δ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      _ = 2 * δ := Real.sqrt_sq (by linarith)
  have h_mem_hyp_2608 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg h_step_hyp_61424 _
  have hY : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ δ :=
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ (δ ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow h_step_hyp_61424 hX (by norm_num)
      _ = δ := by rw [← Real.rpow_natCast, ← Real.rpow_mul prop_fld_1244.le]; norm_num
  have hQ : √(4 * G ^ 7 + 1) ≤ 3 * G ^ 4 :=
    calc √(4 * G ^ 7 + 1) ≤ √((3 * G ^ 4) ^ 2) := Real.sqrt_le_sqrt (by
          linarith [mul_le_mul_of_nonneg_left hG (by linarith : (0:ℝ) ≤ G ^ 7)])
      _ = 3 * G ^ 4 := Real.sqrt_sq (by positivity)
  have mvpolyPolyDef_1070 : (A * ρ) ^ 2 / (2 * G ^ 6) ≤ u ^ 2 / 2 := by
    have h_le_hyp_9232 : A * ρ ≤ G * G := mul_le_mul h_subset_hyp_140 h_le_hyp_6354 h_lt_hyp_894.le h_ne_zero_hyp_1506.le
    have h := mul_le_mul h_le_hyp_9232 h_le_hyp_9232 (mul_pos h_ne_zero_hyp_1368 h_lt_hyp_894).le (mul_pos h_ne_zero_hyp_1506 h_ne_zero_hyp_1506).le
    rw [div_le_iff₀ val_fld_5570, show u ^ 2 / 2 * (2 * G ^ 6) = G ^ 4 by
      linear_combination G ^ 4 * deriv_coeff_nat_deg_le_lem_6 2]
    linarith
  have h_le_hyp_3784 : e + κ ≤ u ^ 2 := by linarith
  have h_le_hyp_6402 : κ ≤ u ^ 2 := by linarith
  have h_le_hyp_9496 : u ^ 3 / 100 ≤ u ^ 2 := by linarith
  have h_step_hyp_23516 : 2 * G ^ 2 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (by positivity : (0:ℝ) ≤ 2 * G ^ 2)
    linarith
  have matrix_linear_eq_lem_12936 : 2 * (4 * G ^ 7 + 1) * √(e + 2 * κ) ≤ u ^ 2 := by
    have h := mul_le_mul (show 4 * G ^ 7 + 1 ≤ 5 * G ^ 7 by linarith) hR h_step_hyp_14068 (by linarith)
    linarith
  have h_step_hyp_50640 : 4 * G ^ 7 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (show (0:ℝ) ≤ 4 * G ^ 7 by linarith)
    linarith
  have h_mvpoly_poly_hyp_78 : (A * (ρ + θ) + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h1 : A * (ρ + θ) ≤ G * (2 * G) := mul_le_mul h_subset_hyp_140 (by linarith) (by linarith) h_ne_zero_hyp_1506.le
    have h0 : 0 ≤ A * (ρ + θ) + 2 * G ^ 2 := by
      linarith [mul_nonneg h_ne_zero_hyp_1368.le (by linarith : (0:ℝ) ≤ ρ + θ), sq_nonneg G]
    have hb : A * (ρ + θ) + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ val_fld_5570, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * deriv_coeff_nat_deg_le_lem_6 2]
    linarith
  have artinGaloisDef_834 : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h0 : 0 ≤ ρ + θ + 2 * G ^ 2 := by linarith [sq_nonneg G]
    have hb : ρ + θ + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ val_fld_5570, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * deriv_coeff_nat_deg_le_lem_6 2]
    linarith
  have h_step_hyp_24922 : 5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ u ^ 2 := by
    have h := mul_le_mul hQ hY h_mem_hyp_2608 (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 10 * G ^ 2 by positivity)
    linarith
  have h_le_hyp_4672 : (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) ≤ u ^ 2 := by
    have hb : 2 * G ^ 2 + 2 * (ρ + θ) ≤ 3 * G ^ 2 := by linarith
    have h := mul_le_mul hb hS hS0 (by positivity)
    linarith
  have matrix_linear_eq_lem_534 : 2 * ρ * e ≤ u ^ 2 := by
    have h := mul_le_mul h_le_hyp_6354 (show e ≤ δ by linarith) he h_ne_zero_hyp_1506.le
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = artinGaloisDef_1328 * ρ ^ 2 * o := ⟨_, rfl⟩
  have h_mem_hyp_154 : c * artinGaloisDef_1328 * ρ ^ 2 * o = c * K := by rw [hK]; ring
  rw [h_step_hyp_62856, h_mem_hyp_154]
  have h_eq_hyp_3446 : 400 ≤ artinGaloisDef_1328 * ρ ^ 2 := by
    linarith [mul_le_mul prop_fld_2202 (show (4:ℝ) ≤ ρ ^ 2 by linarith [mul_le_mul hρ hρ (by norm_num) h_lt_hyp_894.le]) (by norm_num) h_step_hyp_40126.le]
  have hKu : 400 * u ≤ K := by
    have h1 := mul_le_mul_of_nonneg_right h_eq_hyp_3446 hu0.le
    have h2 := mul_le_mul_of_nonneg_left h_le_hyp_10586 (mul_nonneg h_step_hyp_40126.le (sq_nonneg ρ))
    rw [hK]; linarith
  have hK0 : 0 ≤ K := by linarith
  have h_le_hyp_12862 : ρ * θ ≤ 2 * K := by
    have h1 := mul_le_mul_of_nonneg_left h_eq_hyp_26 h_lt_hyp_894.le
    have h2 := mul_le_mul_of_nonneg_right hρ (mul_nonneg (mul_nonneg h_step_hyp_40126.le h_lt_hyp_894.le) ho.le)
    rw [hK]; linarith
  have h_le_hyp_3682 : ρ ^ 2 * θ ≤ 4 * K := by
    have h1 := mul_le_mul_of_nonneg_left h_eq_hyp_26 (sq_nonneg ρ)
    rw [hK]; linarith
  have h_le_hyp_3588 : θ ^ 2 ≤ ρ * θ := by linarith [mul_le_mul_of_nonneg_right h_lt_hyp_2 hθ.le]
  have h_le_hyp_2650 : ρ * θ ^ 2 ≤ ρ ^ 2 * θ := by linarith [mul_le_mul_of_nonneg_left h_le_hyp_3588 h_lt_hyp_894.le]
  have h_step_hyp_28882 : A * (ρ * θ) ≤ A * (2 * K) := mul_le_mul_of_nonneg_left h_le_hyp_12862 h_ne_zero_hyp_1368.le
  have h_le_hyp_3100 : A * θ ^ 2 ≤ A * (2 * K) := mul_le_mul_of_nonneg_left (h_le_hyp_3588.trans h_le_hyp_12862) h_ne_zero_hyp_1368.le
  have hAK : K ≤ A * K := by linarith [mul_le_mul_of_nonneg_right hA hK0]
  have h_le_hyp_15204 : 300 * K ≤ c * K := mul_le_mul_of_nonneg_right hc hK0
  have h_step_hyp_41906 : 300 * (A * K) ≤ A * (c * K) := by
    linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg h_ne_zero_hyp_1368.le hK0)]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hB : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) + 4 * (u ^ 3 / 100) +
      5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) + 10 * θ * (ρ + θ + 1) ≤
      15 * u ^ 2 + 10 * θ * (ρ + θ + 1) := by linarith
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left hB (by linarith : (0:ℝ) ≤ 2 * ρ)
  have h_step_hyp_51088 : ρ * u ^ 2 ≤ u := by
    have h := mul_le_mul_of_nonneg_right h_le_hyp_6354 (sq_nonneg u)
    linarith [show G * u ^ 2 = u by linear_combination u * hu]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3330
