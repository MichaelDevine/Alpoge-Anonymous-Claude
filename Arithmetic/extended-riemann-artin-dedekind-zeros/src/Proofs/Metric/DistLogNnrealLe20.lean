module

public import Proofs.Measure.MeasureZmodNnreal15

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs124.DistLogNs5

open aux_sym_9833 aux_sym_4249 aux_sym_10020

theorem dist_le_lem_360 {w : aux_sym_9833.AuxNs1686} (x y : w.A.M.F) : aux_sym_2804 x ≤ dist x y + aux_sym_2804 y := by
  have h1 := dist_lem x y
  have h2 := (abs_le.mp (aux_le_lem_2748 x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := aux_sym_6881 x
  have h5 := aux_sym_6881 y
  nlinarith [sq_nonneg (aux_sym_2804 x - aux_sym_2804 y - dist x y), sq_nonneg (aux_sym_2804 x - aux_sym_2804 y + dist x y)]

theorem aux_le_lem_10585 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem aux_le_lem_4326 {T G σ' R k : ℝ} (aux_sym_9572 : 1 ≤ T) (h_step_41943 : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (h_step_12408 : 0 ≤ R)
    (hR : R ≤ G ^ 7) : (k + 1) * R ≤ 2 * (σ' * G * T) ^ 8 := by
  have aux_sym_4939 : 1 ≤ G := aux_sym_9572.trans h_step_41943
  have h2 : k + 1 ≤ 2 * T := by linarith
  have e1 : G ^ 7 ≤ G ^ 8 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have e2 : T ≤ T ^ 8 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have aux_sym_7858 : (1 : ℝ) ≤ σ' ^ 8 := one_le_pow₀ hσ
  have aux_sym_755 : G ^ 7 * T ≤ σ' ^ 8 * G ^ 8 * T ^ 8 := by
    have a := mul_le_mul e1 e2 (by linarith) (pow_nonneg (by linarith) _)
    have b := mul_le_mul_of_nonneg_right aux_sym_7858
      (mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ G) 8) (pow_nonneg (by linarith : (0 : ℝ) ≤ T) 8))
    have aux_sym_6595 : σ' ^ 8 * G ^ 8 * T ^ 8 = σ' ^ 8 * (G ^ 8 * T ^ 8) := by ring
    linarith
  calc (k + 1) * R ≤ (2 * T) * G ^ 7 := mul_le_mul h2 hR h_step_12408 (by linarith)
    _ = 2 * (G ^ 7 * T) := by ring
    _ ≤ 2 * (σ' ^ 8 * G ^ 8 * T ^ 8) := by linarith
    _ = 2 * (σ' * G * T) ^ 8 := by ring

theorem aux_le_lem_6026 {T G σ' hi k aux_sym_7877 : ℝ} (aux_sym_9572 : 1 ≤ T) (h_step_41943 : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (aux_sym_6142 : 0 ≤ k)
    (h_step_45126 : σ' + hi ≤ k * σ') (h_step_31340 : 0 ≤ σ' + hi) (h : aux_sym_7877 ≤ (k + 1) * ((σ' + hi) * G ^ 20)) :
    aux_sym_7877 ≤ 4 * (σ' * G * T) ^ 23 := by
  have aux_sym_4939 : 1 ≤ G := aux_sym_9572.trans h_step_41943
  have h_step_41279 : 0 ≤ σ' := by linarith
  have h2 : k + 1 ≤ 2 * T := by linarith
  have h3 : σ' + hi ≤ σ' * T := h_step_45126.trans (by nlinarith)
  have e1 : σ' ≤ σ' ^ 23 := le_self_pow₀ hσ (by norm_num)
  have aux_sym_7858 : G ^ 20 * T ^ 2 ≤ G ^ 23 * T ^ 23 :=
    mul_le_mul (pow_le_pow_right₀ aux_sym_4939 (by norm_num)) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have h4 : σ' * G ^ 20 * T ^ 2 ≤ (σ' * G * T) ^ 23 := by
    calc σ' * G ^ 20 * T ^ 2 = σ' * (G ^ 20 * T ^ 2) := by ring
      _ ≤ σ' ^ 23 * (G ^ 23 * T ^ 23) :=
          mul_le_mul e1 aux_sym_7858 (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) (pow_nonneg h_step_41279 _)
      _ = (σ' * G * T) ^ 23 := by ring
  have h5 : 0 ≤ (σ' * G * T) ^ 23 := pow_nonneg (mul_nonneg (mul_nonneg h_step_41279 (by linarith)) (by linarith)) _
  calc aux_sym_7877 ≤ (k + 1) * ((σ' + hi) * G ^ 20) := h
    _ ≤ (2 * T) * ((σ' * T) * G ^ 20) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _))
          (mul_nonneg h_step_31340 (pow_nonneg (by linarith) _)) (by linarith)
    _ = 2 * (σ' * G ^ 20 * T ^ 2) := by ring
    _ ≤ 4 * (σ' * G * T) ^ 23 := by linarith

theorem log_le_lem_581 {k c cs cp : ℕ} {m Θ hi aux_sym_8064 aux_sym_4386 : ℝ} (aux_sym_9068 : 3 ≤ k) (hc : 1000 ≤ c) (hPl : 2 * cp ≤ cs)
    (hhi : 0 ≤ hi) (h_step_341 : 0 ≤ aux_sym_4386) (h_step_22233 : m ≤ Θ) (hm0 : 0 ≤ m) (h_step_36657 : 0 < cs → 1 ≤ Θ)
    (h_step_21492 : aux_sym_4386 ^ 2 ≤ 4 * (cs : ℝ) * (m + Θ + 1)) :
    14 * ((k : ℝ) + 1) * aux_sym_4386 + 2 * (cp : ℝ) ≤ c * Θ ^ 2 * ((cs : ℝ) * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k)) / 2 := by
  have h_step_26573 : (3 : ℝ) ≤ k := by exact_mod_cast aux_sym_9068
  have h_step_312 : (2 : ℝ) * cp ≤ cs := by exact_mod_cast hPl
  have h_step_27875 : 0 ≤ hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) := mul_nonneg hhi (Real.sqrt_nonneg _)
  have h_step_29575 : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  rcases Nat.eq_zero_or_pos cs with h0 | hpos
  · have hV : aux_sym_4386 ^ 2 ≤ 0 := by
      have := h_step_21492
      rw [h0, Nat.cast_zero, mul_zero, zero_mul] at this
      exact this
    have h_step_37993 : aux_sym_4386 = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp (le_antisymm hV (sq_nonneg _))
    have hcp : cp = 0 := by omega
    rw [h_step_37993, hcp, h0]; simp
  · have hΘ : 1 ≤ Θ := h_step_36657 hpos
    have h_step_2206 : (1 : ℝ) ≤ cs := by exact_mod_cast hpos
    set V : ℝ := 4 * (cs : ℝ) * (m + Θ + 1) with h_step_49860
    have hV1 : 1 ≤ V := by
      have := one_le_mul_of_one_le_of_one_le h_step_2206 (by linarith : (1 : ℝ) ≤ m + Θ + 1)
      rw [h_step_49860]; linarith
    have h_step_29830 : V ≤ V ^ 2 := by
      have := mul_le_mul_of_nonneg_left hV1 (by linarith : (0 : ℝ) ≤ V)
      rw [sq]; linarith
    have h_step_31093 : aux_sym_4386 ≤ V := aux_le_lem_10585 h_step_341 (by linarith) (h_step_21492.trans h_step_29830)
    have h_step_8675 : Θ ≤ Θ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hΘ (by linarith : (0 : ℝ) ≤ Θ)
      rw [sq]; linarith
    have h_step_13742 : V ≤ 12 * (cs : ℝ) * Θ ^ 2 := by
      have a := mul_le_mul_of_nonneg_left (by linarith : m + Θ + 1 ≤ 3 * Θ) (by positivity : (0 : ℝ) ≤ 4 * cs)
      have b := mul_le_mul_of_nonneg_left h_step_8675 (by positivity : (0 : ℝ) ≤ 12 * cs)
      rw [h_step_49860]; linarith
    have aux_sym_8407 : 14 * ((k : ℝ) + 1) * aux_sym_4386 ≤ 14 * (2 * k) * (12 * (cs : ℝ) * Θ ^ 2) :=
      mul_le_mul (by linarith) (h_step_31093.trans h_step_13742) h_step_341 (by positivity)
    have aux_sym_6691 : (2 : ℝ) * cp ≤ 2 * k * cs * Θ ^ 2 := by
      have h1 : (1 : ℝ) ≤ k * Θ ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hΘ)
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs)
      linarith
    have aux_sym_5404 : (0 : ℝ) ≤ k * cs * Θ ^ 2 := by positivity
    have aux_sym_9087 : (0 : ℝ) ≤ c * Θ ^ 2 * cs * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064)) := mul_nonneg (by positivity) h_step_27875
    have aux_sym_7089 := mul_le_mul_of_nonneg_right (by linarith : (676 : ℝ) ≤ c) aux_sym_5404
    linarith

end aux_sym_10207.AuxNs124.DistLogNs5
