module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs5669


theorem aux_lem_26539 {G A ρ o aux_sym_9065 θ e κ c : ℝ} (hG : 7 ≤ G) (hA : 1 ≤ A) (h_step_26352 : A ≤ G) (hρ : 2 ≤ ρ)
    (h_step_22850 : ρ ≤ G) (ho : 0 < o) (h_step_37721 : G⁻¹ ≤ o) (h_step_15911 : o ≤ ρ⁻¹) (aux_sym_10160 : 100 ≤ aux_sym_9065) (hθ : 0 < θ)
    (h_step_170 : θ ≤ ρ) (h_step_235 : θ ≤ 4 * aux_sym_9065 * o) (he : 0 ≤ e) (hκ : 0 ≤ κ)
    (hX : e + 2 * κ ≤ ((200 * G ^ 9)⁻¹) ^ 4) (hc : 300 ≤ c) :
    let t := G ^ 6; let r := 2 * G ^ 2; let r' := 4 * G ^ 7; let ε := (100 * G ^ 3)⁻¹
    let γ := c * aux_sym_9065 * ρ ^ 2 * o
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
  have hγ : γ = c * aux_sym_9065 * ρ ^ 2 * o := rfl
  clear_value t r r' ε γ
  subst ht hr hr' hε hγ
  have h_step_41509 : 0 < G := by linarith
  have h_step_37854 : 0 < A := by linarith
  have h_step_22640 : 0 < ρ := by linarith
  have h_step_35407 : 0 < aux_sym_9065 := by linarith
  have h_step_33481 : θ ≤ G := h_step_170.trans h_step_22850
  have aux_sym_9153 : 0 < 2 * G ^ 6 := by have := pow_pos h_step_41509 6; linarith
  have h7 : 1 ≤ G ^ 7 := one_le_pow₀ (by linarith)
  have h_step_35702 : 7 * G ≤ G ^ 2 := by linarith [mul_le_mul_of_nonneg_right hG h_step_41509.le]
  obtain ⟨u, h_step_37092⟩ : ∃ u : ℝ, u = G⁻¹ := ⟨_, rfl⟩
  rw [← h_step_37092] at h_step_37721
  have hu0 : 0 < u := by rw [h_step_37092]; exact inv_pos.mpr h_step_41509
  have hu : G * u = 1 := by rw [h_step_37092]; exact mul_inv_cancel₀ h_step_41509.ne'
  have aux_sym_5406 : ∀ n : ℕ, (G * u) ^ n = 1 := fun n => by rw [hu, one_pow]
  have h_step_54992 : 7 * u ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hG hu0.le]
  have hu1 : u ≤ 1 := by linarith
  have hu2 : u ^ 2 ≤ u := by linarith [mul_le_mul_of_nonneg_left hu1 hu0.le]
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_step_30043 : 0 < u ^ 3 := pow_pos hu0 3
  have h_step_55641 : (100 * G ^ 3)⁻¹ = u ^ 3 / 100 := by rw [h_step_37092]; ring
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = u ^ 9 / 200 := ⟨_, rfl⟩
  have h_step_47924 : (200 * G ^ 9)⁻¹ = δ := by rw [hδ, h_step_37092]; ring
  rw [h_step_47924] at hX
  have aux_sym_6035 : 0 < δ := by rw [hδ]; exact div_pos (pow_pos hu0 9) (by norm_num)
  have hδ1 : δ ≤ 1 := by
    have := pow_le_one₀ (n := 9) hu0.le hu1
    rw [hδ]; linarith
  have h_step_29665 : δ ≤ u ^ 2 := by
    have := pow_le_pow_of_le_one hu0.le hu1 (by norm_num : 2 ≤ 9)
    rw [hδ]; linarith [pow_pos hu0 9]
  have hδ2 : δ ^ 2 ≤ δ := by linarith [mul_le_mul_of_nonneg_left hδ1 aux_sym_6035.le]
  have h_step_45324 : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one aux_sym_6035.le hδ1 (by norm_num)
  have h_step_54353 : 0 ≤ e + 2 * κ := by linarith
  have h_step_36622 : e + 2 * κ ≤ δ ^ 2 := hX.trans h_step_45324
  have h_step_1549 : G * δ = u ^ 8 / 200 := by rw [hδ]; linear_combination u ^ 8 / 200 * aux_sym_5406 1
  have h_step_46948 : G ^ 2 * δ = u ^ 7 / 200 := by rw [hδ]; linear_combination u ^ 7 / 200 * aux_sym_5406 2
  have h_step_6680 : G ^ 6 * δ = u ^ 3 / 200 := by rw [hδ]; linear_combination u ^ 3 / 200 * aux_sym_5406 6
  have h_step_56151 : G ^ 7 * δ = u ^ 2 / 200 := by rw [hδ]; linear_combination u ^ 2 / 200 * aux_sym_5406 7
  have h_step_35083 : u ^ 7 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_step_20821 : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hS0 : 0 ≤ √(2 * (e + κ)) := Real.sqrt_nonneg _
  have h_step_12408 : 0 ≤ √(e + 2 * κ) := Real.sqrt_nonneg _
  have hR : √(e + 2 * κ) ≤ δ :=
    calc √(e + 2 * κ) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt h_step_36622
      _ = δ := Real.sqrt_sq aux_sym_6035.le
  have hS : √(2 * (e + κ)) ≤ 2 * δ :=
    calc √(2 * (e + κ)) ≤ √((2 * δ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      _ = 2 * δ := Real.sqrt_sq (by linarith)
  have h_step_33655 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg h_step_54353 _
  have hY : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ δ :=
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ (δ ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow h_step_54353 hX (by norm_num)
      _ = δ := by rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_6035.le]; norm_num
  have hQ : √(4 * G ^ 7 + 1) ≤ 3 * G ^ 4 :=
    calc √(4 * G ^ 7 + 1) ≤ √((3 * G ^ 4) ^ 2) := Real.sqrt_le_sqrt (by
          linarith [mul_le_mul_of_nonneg_left hG (by linarith : (0:ℝ) ≤ G ^ 7)])
      _ = 3 * G ^ 4 := Real.sqrt_sq (by positivity)
  have aux_sym_8124 : (A * ρ) ^ 2 / (2 * G ^ 6) ≤ u ^ 2 / 2 := by
    have h_step_32906 : A * ρ ≤ G * G := mul_le_mul h_step_26352 h_step_22850 h_step_22640.le h_step_41509.le
    have h := mul_le_mul h_step_32906 h_step_32906 (mul_pos h_step_37854 h_step_22640).le (mul_pos h_step_41509 h_step_41509).le
    rw [div_le_iff₀ aux_sym_9153, show u ^ 2 / 2 * (2 * G ^ 6) = G ^ 4 by
      linear_combination G ^ 4 * aux_sym_5406 2]
    linarith
  have h_step_13735 : e + κ ≤ u ^ 2 := by linarith
  have h_step_23003 : κ ≤ u ^ 2 := by linarith
  have h_step_33810 : u ^ 3 / 100 ≤ u ^ 2 := by linarith
  have h_step_20834 : 2 * G ^ 2 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (by positivity : (0:ℝ) ≤ 2 * G ^ 2)
    linarith
  have aux_sym_10144 : 2 * (4 * G ^ 7 + 1) * √(e + 2 * κ) ≤ u ^ 2 := by
    have h := mul_le_mul (show 4 * G ^ 7 + 1 ≤ 5 * G ^ 7 by linarith) hR h_step_12408 (by linarith)
    linarith
  have h_step_44842 : 4 * G ^ 7 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (show (0:ℝ) ≤ 4 * G ^ 7 by linarith)
    linarith
  have h_step_27093 : (A * (ρ + θ) + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h1 : A * (ρ + θ) ≤ G * (2 * G) := mul_le_mul h_step_26352 (by linarith) (by linarith) h_step_41509.le
    have h0 : 0 ≤ A * (ρ + θ) + 2 * G ^ 2 := by
      linarith [mul_nonneg h_step_37854.le (by linarith : (0:ℝ) ≤ ρ + θ), sq_nonneg G]
    have hb : A * (ρ + θ) + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ aux_sym_9153, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * aux_sym_5406 2]
    linarith
  have aux_sym_5590 : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h0 : 0 ≤ ρ + θ + 2 * G ^ 2 := by linarith [sq_nonneg G]
    have hb : ρ + θ + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ aux_sym_9153, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * aux_sym_5406 2]
    linarith
  have h_step_22067 : 5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ u ^ 2 := by
    have h := mul_le_mul hQ hY h_step_33655 (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 10 * G ^ 2 by positivity)
    linarith
  have h_step_16952 : (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) ≤ u ^ 2 := by
    have hb : 2 * G ^ 2 + 2 * (ρ + θ) ≤ 3 * G ^ 2 := by linarith
    have h := mul_le_mul hb hS hS0 (by positivity)
    linarith
  have aux_sym_641 : 2 * ρ * e ≤ u ^ 2 := by
    have h := mul_le_mul h_step_22850 (show e ≤ δ by linarith) he h_step_41509.le
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = aux_sym_9065 * ρ ^ 2 * o := ⟨_, rfl⟩
  have h_step_1670 : c * aux_sym_9065 * ρ ^ 2 * o = c * K := by rw [hK]; ring
  rw [h_step_55641, h_step_1670]
  have h_step_19554 : 400 ≤ aux_sym_9065 * ρ ^ 2 := by
    linarith [mul_le_mul aux_sym_10160 (show (4:ℝ) ≤ ρ ^ 2 by linarith [mul_le_mul hρ hρ (by norm_num) h_step_22640.le]) (by norm_num) h_step_35407.le]
  have hKu : 400 * u ≤ K := by
    have h1 := mul_le_mul_of_nonneg_right h_step_19554 hu0.le
    have h2 := mul_le_mul_of_nonneg_left h_step_37721 (mul_nonneg h_step_35407.le (sq_nonneg ρ))
    rw [hK]; linarith
  have hK0 : 0 ≤ K := by linarith
  have h_step_46220 : ρ * θ ≤ 2 * K := by
    have h1 := mul_le_mul_of_nonneg_left h_step_235 h_step_22640.le
    have h2 := mul_le_mul_of_nonneg_right hρ (mul_nonneg (mul_nonneg h_step_35407.le h_step_22640.le) ho.le)
    rw [hK]; linarith
  have h_step_13329 : ρ ^ 2 * θ ≤ 4 * K := by
    have h1 := mul_le_mul_of_nonneg_left h_step_235 (sq_nonneg ρ)
    rw [hK]; linarith
  have h_step_13036 : θ ^ 2 ≤ ρ * θ := by linarith [mul_le_mul_of_nonneg_right h_step_170 hθ.le]
  have h_step_9811 : ρ * θ ^ 2 ≤ ρ ^ 2 * θ := by linarith [mul_le_mul_of_nonneg_left h_step_13036 h_step_22640.le]
  have h_step_25530 : A * (ρ * θ) ≤ A * (2 * K) := mul_le_mul_of_nonneg_left h_step_46220 h_step_37854.le
  have h_step_11412 : A * θ ^ 2 ≤ A * (2 * K) := mul_le_mul_of_nonneg_left (h_step_13036.trans h_step_46220) h_step_37854.le
  have hAK : K ≤ A * K := by linarith [mul_le_mul_of_nonneg_right hA hK0]
  have h_step_55273 : 300 * K ≤ c * K := mul_le_mul_of_nonneg_right hc hK0
  have h_step_36980 : 300 * (A * K) ≤ A * (c * K) := by
    linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg h_step_37854.le hK0)]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hB : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) + 4 * (u ^ 3 / 100) +
      5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) + 10 * θ * (ρ + θ + 1) ≤
      15 * u ^ 2 + 10 * θ * (ρ + θ + 1) := by linarith
  have aux_sym_10106 := mul_le_mul_of_nonneg_left hB (by linarith : (0:ℝ) ≤ 2 * ρ)
  have h_step_45238 : ρ * u ^ 2 ≤ u := by
    have h := mul_le_mul_of_nonneg_right h_step_22850 (sq_nonneg u)
    linarith [show G * u ^ 2 = u by linear_combination u * hu]
  linarith

end aux_sym_10207.AuxNs1824.AuxNs5669
