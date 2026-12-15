module
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs2014

theorem core_arithmetic_le_lem_6780 {M a c : ℕ} (hM : 1 ≤ M) (hc : 1000 * (a + 2) * M ≤ c) :
    (M + 1) * (21 * a + 132) ≤ c := by
  nlinarith [Nat.mul_le_mul_left a hM]

set_option maxHeartbeats 800000 in
theorem log_le_lem_1558 {T β N R G' PolynomialRingsNs1156 ComplexAnalyticNs18 B₁ B₂ artinGaloisDef_1328 : ℝ} {c c₁ mvpoly_poly_coeff_le_lem_92 k : ℕ}
    (hT : 2 ≤ T) (prop_fld_2202 : 1 ≤ artinGaloisDef_1328) (h_lt_hyp_1864 : artinGaloisDef_1328 ^ 10 ≤ T) (hβ : T ^ c ≤ β) (hR : 1 ≤ R) (h_le_hyp_7986 : R ^ c ≤ β)
    (hN1 : 1 ≤ N) (hN : N ≤ (T ^ 20) ^ c₁ + 1) (h_le_hyp_11490 : 1 ≤ G') (hG' : Real.log (β * G') ≤ T ^ 20)
    (h_eq_zero_hyp_128 : mvpoly_poly_coeff_le_lem_92 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (mvpoly_poly_coeff_le_lem_92 + 2) * (k + 2) * (c₁ + 2) ≤ c) (hc₁ : 100 ≤ c₁)
    (h_le_hyp_13314 : 0 ≤ B₁) (hB₁ : B₁ ≤ (N * T ^ k) ^ (c₁ + 2)) (h_le_hyp_3046 : 0 ≤ B₂) (hB₂ : B₂ ≤ (N * T ^ k) ^ (c₁ + 2))
    (h_le_hyp_13620 : 1 ≤ PolynomialRingsNs1156) (hRs : PolynomialRingsNs1156 ≤ (N * R * T ^ 20) ^ mvpoly_poly_coeff_le_lem_92 + (T ^ k) ^ (c₁ + 110)) (h_le_hyp_7732 : 0 ≤ ComplexAnalyticNs18)
    (hBs : ComplexAnalyticNs18 ≤ N * G' + (N * R * T ^ 20) ^ mvpoly_poly_coeff_le_lem_92 + β * (T ^ k) ^ c₁) :
    2 * (N * R * T ^ 20 * Real.log (β * G')) ^ mvpoly_poly_coeff_le_lem_92 + 2 * B₁ + B₂ +
        100 * artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log (100 * PolynomialRingsNs1156 / ((T ^ k) ^ 20)⁻¹) +
        100 * artinGaloisDef_1328 ^ 3 * (22 * PolynomialRingsNs1156 + 56) * Real.log (100 * artinGaloisDef_1328 * (22 * PolynomialRingsNs1156 + 56) *
          (2 * ComplexAnalyticNs18 + 2 * B₁ + 100 * artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log (100 * PolynomialRingsNs1156 / ((T ^ k) ^ 20)⁻¹) + B₂ + 3) / ((T ^ k) ^ 20)⁻¹) ^ 2 ≤
      N * β := by
  simp only [div_inv_eq_mul]
  have val_fld_5822 : (1:ℝ) ≤ T := by linarith
  have val_fld_2864 : (0:ℝ) ≤ T := by linarith
  have h_le_hyp_2972 : (1:ℝ) ≤ β := le_trans (one_le_pow₀ val_fld_5822) hβ
  have h_ne_zero_hyp_1696 : (0:ℝ) ≤ β := by linarith
  have h_step_hyp_14068 : (0:ℝ) ≤ R := by linarith
  have val_fld_4070 : (0:ℝ) ≤ N := by linarith
  have h_step_hyp_40126 : (0:ℝ) ≤ artinGaloisDef_1328 := by linarith
  have h_lt_hyp_906 : (0:ℝ) ≤ PolynomialRingsNs1156 := by linarith
  have h_ne_zero_hyp_712 : (0:ℝ) ≤ G' := by linarith
  obtain ⟨M0, prop_fld_1538⟩ : ∃ M0 : ℕ, M0 = (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  have h_le_hyp_13846 : k + 2 ≤ M0 := by rw [prop_fld_1538]; nlinarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = T ^ M0 * R := ⟨_, rfl⟩
  have h_step_hyp_10942 : 1 ≤ T ^ M0 := one_le_pow₀ val_fld_5822
  have hg1 : 1 ≤ g := by rw [hg]; exact one_le_mul_of_one_le_of_one_le h_step_hyp_10942 hR
  have hg0 : 0 ≤ g := by linarith
  have h_step_hyp_8726 : ∀ j, j ≤ M0 → T ^ j ≤ g := fun j hj => by
    rw [hg]
    calc T ^ j ≤ T ^ M0 := pow_le_pow_right₀ val_fld_5822 hj
      _ ≤ T ^ M0 * R := le_mul_of_one_le_right (by linarith) hR
  have h_le_hyp_1140 : R ≤ g := by rw [hg]; exact le_mul_of_one_le_left h_step_hyp_14068 h_step_hyp_10942
  have h_le_hyp_13074 : T ≤ g := by simpa using h_step_hyp_8726 1 (by omega)
  have h_le_hyp_2348 : (100:ℝ) ≤ g := by
    have h2 : (2:ℝ) ^ 7 ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    have := h_step_hyp_8726 7 (by omega)
    norm_num at h2; linarith
  have hgp : ∀ a b : ℕ, a ≤ b → g ^ a ≤ g ^ b := fun a b h => pow_le_pow_right₀ hg1 h
  have h_step_hyp_6166 : ∀ a : ℕ, 1 ≤ g ^ a := fun a => one_le_pow₀ hg1
  have hgn : ∀ n : ℕ, (n:ℝ) ≤ g ^ n := fun n => by
    have h1 := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) n
    have h2 : (2:ℝ) ^ n ≤ g ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    norm_num at h1; linarith
  have hN' : N ≤ T ^ (20 * c₁ + 1) := by
    have e1 : (T ^ 20) ^ c₁ = T ^ (20 * c₁) := by rw [← pow_mul]
    have e2 : T ^ (20 * c₁ + 1) = T ^ (20 * c₁) * T := pow_succ _ _
    have h1 : (1:ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ val_fld_5822
    have h2 := mul_le_mul_of_nonneg_left hT (by linarith : (0:ℝ) ≤ T ^ (20 * c₁))
    rw [e2]; rw [e1] at hN; linarith
  have h_ne_zero_hyp_1574 : N ≤ g := hN'.trans (h_step_hyp_8726 _ (by omega))
  have h_le_hyp_12366 : T ^ 20 ≤ g := h_step_hyp_8726 20 (by omega)
  have val_fld_588 : 1 ≤ β * G' := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 h_le_hyp_11490
  have h_le_hyp_4022 : 0 ≤ Real.log (β * G') := Real.log_nonneg val_fld_588
  have h_step_hyp_54720 : Real.log (β * G') ≤ g := hG'.trans h_le_hyp_12366
  have h_le_hyp_15104 : N * R * T ^ 20 ≤ g ^ 3 := by
    calc N * R * T ^ 20 ≤ g * g * g := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ 3 := by ring
  have hA : 2 * (N * R * T ^ 20 * Real.log (β * G')) ^ mvpoly_poly_coeff_le_lem_92 ≤ g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 131) := by
    have h1 : N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 4 := by
      calc N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 3 * g := by
            gcongr
            all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
        _ = g ^ 4 := by ring
    have h2 : (N * R * T ^ 20 * Real.log (β * G')) ^ mvpoly_poly_coeff_le_lem_92 ≤ g ^ (4 * mvpoly_poly_coeff_le_lem_92) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 mvpoly_poly_coeff_le_lem_92
    have h3 : g ^ (4 * mvpoly_poly_coeff_le_lem_92 + 1) = g ^ (4 * mvpoly_poly_coeff_le_lem_92) * g := pow_succ _ _
    have h4 := hgp (4 * mvpoly_poly_coeff_le_lem_92 + 1) (21 * mvpoly_poly_coeff_le_lem_92 + 131) (by omega)
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (4 * mvpoly_poly_coeff_le_lem_92))
    linarith
  have val_fld_5392 : 2 * B₁ + B₂ ≤ g ^ 3 := by
    have h_step_hyp_44056 : N * T ^ k ≤ (T ^ (k + 2)) ^ 2 := by
      calc N * T ^ k ≤ T ^ (20 * c₁ + 1) * T ^ k := mul_le_mul_of_nonneg_right hN' (by positivity)
        _ = T ^ (20 * c₁ + 1 + k) := (pow_add T (20 * c₁ + 1) k).symm
        _ ≤ T ^ ((k + 2) * 2) := pow_le_pow_right₀ val_fld_5822 (by omega)
        _ = (T ^ (k + 2)) ^ 2 := by rw [pow_mul]
    have hP : (N * T ^ k) ^ (c₁ + 2) ≤ g ^ 2 := by
      calc (N * T ^ k) ^ (c₁ + 2) ≤ ((T ^ (k + 2)) ^ 2) ^ (c₁ + 2) :=
            pow_le_pow_left₀ (by positivity) h_step_hyp_44056 _
        _ = (T ^ M0) ^ 2 := by rw [prop_fld_1538]; ring
        _ ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) (h_step_hyp_8726 M0 le_rfl) 2
    have h3 : g ^ 3 = g ^ 2 * g := pow_succ _ _
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (3:ℝ) ≤ g) (pow_nonneg hg0 2)
    linarith
  have hB : 2 * B₁ + B₂ ≤ g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 131) := val_fld_5392.trans (hgp _ _ (by omega))
  have h_eq_hyp_1636 : (N * R * T ^ 20) ^ mvpoly_poly_coeff_le_lem_92 ≤ g ^ (3 * mvpoly_poly_coeff_le_lem_92) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h_le_hyp_15104 mvpoly_poly_coeff_le_lem_92
  have h_le_hyp_8480 : PolynomialRingsNs1156 ≤ g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 4) := by
    have h2 : (T ^ k) ^ (c₁ + 110) ≤ g ^ 3 := by
      calc (T ^ k) ^ (c₁ + 110) = T ^ (k * (c₁ + 110)) := by rw [← pow_mul]
        _ ≤ T ^ (M0 * 3) := pow_le_pow_right₀ val_fld_5822 (by rw [prop_fld_1538]; nlinarith [Nat.mul_le_mul_left k hc₁])
        _ = (T ^ M0) ^ 3 := by rw [pow_mul]
        _ ≤ g ^ 3 := pow_le_pow_left₀ (by positivity) (h_step_hyp_8726 M0 le_rfl) 3
    have h3 := hgp (3 * mvpoly_poly_coeff_le_lem_92) (3 * mvpoly_poly_coeff_le_lem_92 + 3) (by omega)
    have h4 := hgp 3 (3 * mvpoly_poly_coeff_le_lem_92 + 3) (by omega)
    have h5 : g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 4) = g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 3) * g := pow_succ _ _
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (3 * mvpoly_poly_coeff_le_lem_92 + 3))
    linarith
  have h_le_hyp_2248 : (T ^ k) ^ 20 ≤ g ^ 20 := pow_le_pow_left₀ (by positivity) (h_step_hyp_8726 k (by omega)) 20
  have h_le_hyp_5434 : (1:ℝ) ≤ (T ^ k) ^ 20 := one_le_pow₀ (one_le_pow₀ val_fld_5822)
  have h_le_hyp_7780 : artinGaloisDef_1328 ≤ g := (le_self_pow₀ prop_fld_2202 (by norm_num : (10:ℕ) ≠ 0)).trans (h_lt_hyp_1864.trans h_le_hyp_13074)
  set PolynomialRingsNs1846 := 100 * PolynomialRingsNs1156 * (T ^ k) ^ 20 with hX1
  have h_le_hyp_10560 : 1 ≤ PolynomialRingsNs1846 := by
    rw [hX1]; exact one_le_mul_of_one_le_of_one_le (by linarith) h_le_hyp_5434
  have val_fld_5668 : Real.log PolynomialRingsNs1846 ≤ g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 25) := by
    calc Real.log PolynomialRingsNs1846 ≤ PolynomialRingsNs1846 := Real.log_le_self (by linarith)
      _ ≤ g * g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 4) * g ^ 20 := by
          rw [hX1]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 25) := by ring
  have val_fld_4048 : 0 ≤ Real.log PolynomialRingsNs1846 := Real.log_nonneg h_le_hyp_10560
  have val_fld_5594 : 0 ≤ 100 * artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log PolynomialRingsNs1846 := by positivity
  have hC : 100 * artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log PolynomialRingsNs1846 ≤ g ^ (6 * mvpoly_poly_coeff_le_lem_92 + 31) := by
    calc 100 * artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log PolynomialRingsNs1846 ≤ g * g * g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 4) * g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 25) := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (6 * mvpoly_poly_coeff_le_lem_92 + 31) := by ring
  have hC' : 100 * artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log PolynomialRingsNs1846 ≤ g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 131) := hC.trans (hgp _ _ (by omega))
  have h_step_hyp_13956 : ComplexAnalyticNs18 ≤ g * G' + g ^ (3 * mvpoly_poly_coeff_le_lem_92) + β * g := by
    have h1 : (T ^ k) ^ c₁ ≤ g := by rw [← pow_mul]; exact h_step_hyp_8726 _ (by rw [prop_fld_1538]; nlinarith)
    linarith [mul_le_mul_of_nonneg_right h_ne_zero_hyp_1574 h_ne_zero_hyp_712, mul_le_mul_of_nonneg_left h1 h_ne_zero_hyp_1696]
  set Z := β * G' with IsConvexMeasureExistsPred82
  set w := g ^ (6 * mvpoly_poly_coeff_le_lem_92 + 31) with hw
  have hw1 : 1 ≤ w := h_step_hyp_6166 _
  have h_step_hyp_46626 : g ≤ w := by simpa using hgp 1 (6 * mvpoly_poly_coeff_le_lem_92 + 31) (by omega)
  have h_le_hyp_8936 : G' ≤ Z := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_2972 h_ne_zero_hyp_712; rw [one_mul] at this; rw [IsConvexMeasureExistsPred82]; exact this
  have h_le_hyp_1136 : β ≤ Z := by rw [IsConvexMeasureExistsPred82]; exact le_mul_of_one_le_right h_ne_zero_hyp_1696 h_le_hyp_11490
  set I := 2 * ComplexAnalyticNs18 + 2 * B₁ + 100 * artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log PolynomialRingsNs1846 + B₂ + 3 with hI
  have has_deriv_eq_lem_70 : 3 ≤ I := by rw [hI]; linarith
  have hI' : I ≤ 11 * (w * Z) := by
    have e1 : g * G' ≤ w * Z := mul_le_mul h_step_hyp_46626 h_le_hyp_8936 h_ne_zero_hyp_712 (by linarith)
    have e2 : β * g ≤ w * Z := by
      have := mul_le_mul h_le_hyp_1136 h_step_hyp_46626 hg0 (by linarith : 0 ≤ Z); linarith [mul_comm Z w]
    have matrix_linear_eq_lem_9940 : g ^ (3 * mvpoly_poly_coeff_le_lem_92) ≤ w := hgp _ _ (by omega)
    have matrix_linear_eq_lem_662 : g ^ 3 ≤ w := hgp _ _ (by omega)
    have matrix_linear_eq_lem_8308 : w ≤ w * Z := le_mul_of_one_le_right (by linarith) val_fld_588
    have core_arithmetic_eq_lem_18972 : 1 ≤ w * Z := one_le_mul_of_one_le_of_one_le hw1 val_fld_588
    rw [hI]; linarith
  set Y := 100 * artinGaloisDef_1328 * (22 * PolynomialRingsNs1156 + 56) * I * (T ^ k) ^ 20 with hY
  have h_le_hyp_11368 : 1 ≤ Y := by
    rw [hY]
    have a1 : 1 ≤ 100 * artinGaloisDef_1328 := by linarith
    have a2 : 1 ≤ 22 * PolynomialRingsNs1156 + 56 := by linarith
    have a3 : 1 ≤ I := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le a1 a2) a3) h_le_hyp_5434
  have h_le_hyp_1480 : Y ≤ g ^ (9 * mvpoly_poly_coeff_le_lem_92 + 59) * Z := by
    have a1 : 100 * artinGaloisDef_1328 ≤ g * g := mul_le_mul h_le_hyp_2348 h_le_hyp_7780 h_step_hyp_40126 hg0
    have a2 : 22 * PolynomialRingsNs1156 + 56 ≤ 78 * g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 4) := by linarith
    calc Y ≤ (g * g) * (78 * g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 4)) * (11 * (w * Z)) * g ^ 20 := by
          rw [hY]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 858 * ((g * g) * g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 4) * w * g ^ 20 * Z) := by ring
      _ ≤ (g * g) * ((g * g) * g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 4) * w * g ^ 20 * Z) := by
          apply mul_le_mul_of_nonneg_right (by linarith [mul_le_mul h_le_hyp_2348 h_le_hyp_2348 (by norm_num) hg0] : (858:ℝ) ≤ g * g)
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (9 * mvpoly_poly_coeff_le_lem_92 + 59) * Z := by rw [hw]; ring
  have h_log_hyp_74 : Real.log Y ≤ g ^ (9 * mvpoly_poly_coeff_le_lem_92 + 61) := by
    have hgl : Real.log g ≤ g := Real.log_le_self hg0
    have h_log_le_hyp_952 : 0 ≤ Real.log g := Real.log_nonneg hg1
    have hn := hgn (9 * mvpoly_poly_coeff_le_lem_92 + 59)
    calc Real.log Y ≤ Real.log (g ^ (9 * mvpoly_poly_coeff_le_lem_92 + 59) * Z) := Real.log_le_log (by linarith) h_le_hyp_1480
      _ = ((9 * mvpoly_poly_coeff_le_lem_92 + 59 : ℕ) : ℝ) * Real.log g + Real.log Z := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
      _ ≤ g ^ (9 * mvpoly_poly_coeff_le_lem_92 + 59) * g + g := by
          gcongr
      _ ≤ g ^ (9 * mvpoly_poly_coeff_le_lem_92 + 61) := by
          have e1 : g ^ (9 * mvpoly_poly_coeff_le_lem_92 + 61) = g ^ (9 * mvpoly_poly_coeff_le_lem_92 + 59) * g * g := by ring
          have u1 : g ≤ g ^ (9 * mvpoly_poly_coeff_le_lem_92 + 59) * g := le_mul_of_one_le_left hg0 (h_step_hyp_6166 _)
          have core_arithmetic_eq_lem_20322 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (by linarith : 0 ≤ g ^ (9 * mvpoly_poly_coeff_le_lem_92 + 59) * g)
          linarith
  have h_log_le_hyp_808 : 0 ≤ Real.log Y := Real.log_nonneg h_le_hyp_11368
  have hD : 100 * artinGaloisDef_1328 ^ 3 * (22 * PolynomialRingsNs1156 + 56) * Real.log Y ^ 2 ≤ g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 131) := by
    have a1 : artinGaloisDef_1328 ^ 3 ≤ g ^ 3 := pow_le_pow_left₀ h_step_hyp_40126 h_le_hyp_7780 3
    have a2 : 22 * PolynomialRingsNs1156 + 56 ≤ 78 * g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 4) := by linarith
    have a3 : Real.log Y ^ 2 ≤ (g ^ (9 * mvpoly_poly_coeff_le_lem_92 + 61)) ^ 2 := pow_le_pow_left₀ h_log_le_hyp_808 h_log_hyp_74 2
    calc 100 * artinGaloisDef_1328 ^ 3 * (22 * PolynomialRingsNs1156 + 56) * Real.log Y ^ 2
        ≤ g * g ^ 3 * (78 * g ^ (3 * mvpoly_poly_coeff_le_lem_92 + 4)) * (g ^ (9 * mvpoly_poly_coeff_le_lem_92 + 61)) ^ 2 := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 78 * g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 130) := by ring
      _ ≤ g * g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 130) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hg0 _)
      _ = g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 131) := by ring
  have hc0 : c ≠ 0 := by
    intro h; rw [h] at hc
    have : 0 < 1000 * (mvpoly_poly_coeff_le_lem_92 + 2) * (k + 2) * (c₁ + 2) := by positivity
    omega
  have h_step_hyp_19550 : 1 ≤ M0 := by omega
  have matrix_linear_eq_lem_5150 : (M0 + 1) * (21 * mvpoly_poly_coeff_le_lem_92 + 132) ≤ c := by
    have e : 1000 * (mvpoly_poly_coeff_le_lem_92 + 2) * (k + 2) * (c₁ + 2) = 1000 * (mvpoly_poly_coeff_le_lem_92 + 2) * M0 := by rw [prop_fld_1538]; ring
    rw [e] at hc
    exact core_arithmetic_le_lem_6780 h_step_hyp_19550 hc
  have hfin : g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 132) ≤ β := by
    have h : (g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 132)) ^ c ≤ β ^ c := by
      calc (g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 132)) ^ c
          = (T ^ c) ^ (M0 * (21 * mvpoly_poly_coeff_le_lem_92 + 132)) * (R ^ c) ^ (21 * mvpoly_poly_coeff_le_lem_92 + 132) := by rw [hg]; ring
        _ ≤ β ^ (M0 * (21 * mvpoly_poly_coeff_le_lem_92 + 132)) * β ^ (21 * mvpoly_poly_coeff_le_lem_92 + 132) := by
          gcongr
        _ = β ^ ((M0 + 1) * (21 * mvpoly_poly_coeff_le_lem_92 + 132)) := by ring
        _ ≤ β ^ c := pow_le_pow_right₀ h_le_hyp_2972 matrix_linear_eq_lem_5150
    exact (pow_le_pow_iff_left₀ (by positivity) h_ne_zero_hyp_1696 hc0).1 h
  have h4 : 4 * g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 131) ≤ g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 132) := by
    have e : g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 132) = g ^ (21 * mvpoly_poly_coeff_le_lem_92 + 131) * g := pow_succ _ _
    have := mul_le_mul_of_nonneg_left (by linarith : (4:ℝ) ≤ g) (pow_nonneg hg0 (21 * mvpoly_poly_coeff_le_lem_92 + 131))
    linarith
  have h_not_hyp_44 : β ≤ N * β := le_mul_of_one_le_left h_ne_zero_hyp_1696 hN1
  linarith

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs2014
