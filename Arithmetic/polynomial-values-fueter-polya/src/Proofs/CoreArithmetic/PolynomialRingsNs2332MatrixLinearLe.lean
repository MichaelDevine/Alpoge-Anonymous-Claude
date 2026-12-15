module
public import Proofs.PolynomialRings.PolynomialRingsNs2332PolynomialRings548

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
open Arithmetic2.V.EffectiveForm

variable {G : ℕ → ℕ}

private lemma matrix_linear_le_lem_76 (hG : CoreArithmeticNs3170 G) (a b : ℕ) : a ^ b ≤ G (a + b) :=
  calc a ^ b ≤ (a + b + 2) ^ b := Nat.pow_le_pow_left (by omega) b
    _ ≤ (a + b + 2) ^ (a + b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (a + b) := hG.2 _

private lemma core_arithmetic_le_lem_3604 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private lemma core_arithmetic_le_lem_6346 (hG : CoreArithmeticNs3170 G) {M : ℕ} (hM : 2 ≤ M) : M ^ 4 ≤ G M :=
  calc M ^ 4 ≤ (M + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (M + 2) ^ (M + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G M := hG.2 M

private lemma mono_le_lem_44 (hG : CoreArithmeticNs3170 G) (n : ℕ) : Monotone fun k => G^[k] n :=
  monotone_nat_of_le_succ fun k => by
    simp only [Function.iterate_succ_apply']
    exact core_arithmetic_le_lem_3604 hG _

private lemma core_arithmetic_le_lem_3754 (hG : CoreArithmeticNs3170 G) (n : ℕ) : 1000 ≤ G^[2] n := by
  have h4 : 4 ≤ G n :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G n := hG.2 n
  show 1000 ≤ G (G n)
  calc 1000 ≤ 6 ^ 6 := by norm_num
    _ ≤ (G n + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    _ ≤ (G n + 2) ^ (G n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G n) := hG.2 _

private lemma coprime_le_lem_8 {M x : ℕ} (hM : 1000 ≤ M) (hx : x ≤ 1000 * M ^ 3) : x ≤ M ^ 4 :=
  calc x ≤ 1000 * M ^ 3 := hx
    _ ≤ M * M ^ 3 := Nat.mul_le_mul_right _ hM
    _ = M ^ 4 := by ring

private lemma exp_le_lem_424 (x : ℕ) : ⌈Real.exp x⌉₊ ≤ 3 ^ x := by
  rw [Nat.ceil_le, ← Real.exp_one_pow]
  push_cast
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) x

private lemma core_arithmetic_le_lem_3228 (n : ℕ) : min (1 / ((n : ℝ) + 1) / 8) (1 / 4) = 1 / ((n : ℝ) + 1) / 8 := by
  apply min_eq_left
  have h : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith

private lemma core_arithmetic_eq_lem_8612 (n : ℕ) (c : ℝ) : c / (1 / ((n : ℝ) + 1) / 8) = c * (((n : ℝ) + 1) * 8) := by
  rw [div_div, div_div_eq_mul_div, div_one]

private lemma core_arithmetic_eq_lem_16388 (n : ℕ) : polynomialRingsDef_956 (1 / ((n : ℝ) + 1) / 8) = 320 * (n + 1) + 40 := by
  unfold polynomialRingsDef_956
  rw [core_arithmetic_le_lem_3228, core_arithmetic_eq_lem_8612]
  have h : (40 : ℝ) * (((n : ℝ) + 1) * 8) = ((320 * (n + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [h, Nat.ceil_natCast]

private lemma core_arithmetic_le_lem_2906 (n : ℕ) :
    expDef_58 G (1 / ((n : ℝ) + 1) / 8) ≤
      3 ^ (32 * (1 + G (320 * (n + 1) + 40 + 1)) * (n + 1)) +
        (6 * G (G (320 * (n + 1) + 40) + (320 * (n + 1) + 40)) + 6) ^ (16 * (n + 1)) := by
  unfold expDef_58
  rw [core_arithmetic_eq_lem_16388, core_arithmetic_le_lem_3228, core_arithmetic_eq_lem_8612, core_arithmetic_eq_lem_8612]
  apply Nat.add_le_add
  · have h : (4 + 4 * (G (320 * (n + 1) + 40 + 1) : ℝ)) * (((n : ℝ) + 1) * 8) =
        ((32 * (1 + G (320 * (n + 1) + 40 + 1)) * (n + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [h]
    exact exp_le_lem_424 _
  · have h : (2 : ℝ) * (((n : ℝ) + 1) * 8) = ((16 * (n + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [h, Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]

private lemma core_arithmetic_eq_lem_18014 (n : ℕ) :
    Pair.coreArithmeticDef_444 (1 / ((n : ℝ) + 1) / 8) = (((16 * (n + 1) + 1) ^ 2 ^ (8 * (n + 1)) : ℕ) : ℝ) := by
  unfold Pair.coreArithmeticDef_444
  rw [core_arithmetic_eq_lem_8612, core_arithmetic_eq_lem_8612]
  have h₁ : (1 : ℝ) * (((n : ℝ) + 1) * 8) = ((8 * (n + 1) : ℕ) : ℝ) := by push_cast; ring
  have h₂ : (1 : ℝ) + 2 * (((n : ℝ) + 1) * 8) = ((16 * (n + 1) + 1 : ℕ) : ℝ) := by push_cast; ring
  have h₃ : (2 : ℝ) ^ (8 * (n + 1)) = ((2 ^ (8 * (n + 1)) : ℕ) : ℝ) := by norm_cast
  rw [h₁, h₂, Real.rpow_natCast, h₃, Real.rpow_natCast]
  exact (Nat.cast_pow _ _).symm

private lemma artin_galois_le_lem_1264 (hG : CoreArithmeticNs3170 G) (n T : ℕ)
    (hT : T ≤ 3 ^ (32 * (1 + G (320 * (n + 1) + 40 + 1)) * (n + 1)) +
        (6 * G (G (320 * (n + 1) + 40) + (320 * (n + 1) + 40)) + 6) ^ (16 * (n + 1))) :
    204 * (16 * (n + 1) + 1) ^ 2 ^ (8 * (n + 1)) * (2 * T + 1) ^ 3 ≤ G^[10] n := by
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ k, 2 ≤ k → 1000 ≤ G^[k] n := fun k hk =>
    (core_arithmetic_le_lem_3754 hG n).trans (mono_le_lem_44 hG n hk)
  have ge : ∀ k, n ≤ G^[k] n := fun k => mono_le_lem_44 hG n (Nat.zero_le k)
  have mono : ∀ j k, j ≤ k → G^[j] n ≤ G^[k] n := fun j k h => mono_le_lem_44 hG n h
  have convexMeasureDef_696 : ∀ k, 2 ≤ k → G^[k] n ≤ (G^[k] n) ^ 3 := fun k _ => Nat.le_self_pow (by norm_num) _
  have up : ∀ k x, 2 ≤ k → x ≤ 1000 * (G^[k] n) ^ 3 → x ≤ G^[k + 1] n := fun k x hk hx => by
    rw [Function.iterate_succ_apply']
    exact (coprime_le_lem_8 (matrix_linear_mem_of_mvpoly_poly_lem_134 k hk) hx).trans (core_arithmetic_le_lem_6346 hG (by linarith [matrix_linear_mem_of_mvpoly_poly_lem_134 k hk]))
  have app : ∀ k x, x ≤ G^[k] n → G x ≤ G^[k + 1] n := fun k x hx => by
    rw [Function.iterate_succ_apply']
    exact hG.1 hx
  have hs : 320 * (n + 1) + 40 + 1 ≤ G^[3] n :=
    up 2 _ le_rfl (by linarith [ge 2, matrix_linear_mem_of_mvpoly_poly_lem_134 2 le_rfl, convexMeasureDef_696 2 le_rfl])
  have ha : G (320 * (n + 1) + 40 + 1) ≤ G^[4] n := app 3 _ hs
  have hgs : G (320 * (n + 1) + 40) ≤ G^[4] n := app 3 _ (by omega)
  have hx : 3 + 32 * (1 + G (320 * (n + 1) + 40 + 1)) * (n + 1) ≤ G^[5] n := by
    apply up 4 _ (by norm_num)
    have h₁ := ge 4
    have h₂ := matrix_linear_mem_of_mvpoly_poly_lem_134 4 (by norm_num)
    have h₃ : (1 + G (320 * (n + 1) + 40 + 1)) * (n + 1) ≤ (2 * G^[4] n) * (2 * G^[4] n) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h₄ : G^[4] n * G^[4] n ≤ (G^[4] n) ^ 3 := by
      calc G^[4] n * G^[4] n = 1 * (G^[4] n) ^ 2 := by ring
        _ ≤ G^[4] n * (G^[4] n) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = (G^[4] n) ^ 3 := by ring
    nlinarith
  have matrix_linear_eq_lem_5150 : 3 ^ (32 * (1 + G (320 * (n + 1) + 40 + 1)) * (n + 1)) ≤ G^[6] n :=
    (matrix_linear_le_lem_76 hG _ _).trans (app 5 _ hx)
  have hb : G (G (320 * (n + 1) + 40) + (320 * (n + 1) + 40)) ≤ G^[6] n :=
    app 5 _ (up 4 _ (by norm_num) (by linarith [ge 4, matrix_linear_mem_of_mvpoly_poly_lem_134 4 (by norm_num), convexMeasureDef_696 4 (by norm_num), hs, mono 3 4 (by norm_num)]))
  have hy : 6 * G (G (320 * (n + 1) + 40) + (320 * (n + 1) + 40)) + 6 + 16 * (n + 1) ≤ G^[7] n :=
    up 6 _ (by norm_num) (by linarith [ge 6, matrix_linear_mem_of_mvpoly_poly_lem_134 6 (by norm_num), convexMeasureDef_696 6 (by norm_num)])
  have deriv_coeff_nat_deg_le_lem_6 : (6 * G (G (320 * (n + 1) + 40) + (320 * (n + 1) + 40)) + 6) ^ (16 * (n + 1)) ≤ G^[8] n :=
    (matrix_linear_le_lem_76 hG _ _).trans (app 7 _ hy)
  have hT' : 2 * T + 1 ≤ 5 * G^[8] n := by
    have := mono 6 8 (by norm_num)
    have := matrix_linear_mem_of_mvpoly_poly_lem_134 8 (by norm_num)
    omega
  have h_step_hyp_36490 : (2 * T + 1) ^ 3 ≤ G^[9] n := by
    apply up 8 _ (by norm_num)
    calc (2 * T + 1) ^ 3 ≤ (5 * G^[8] n) ^ 3 := Nat.pow_le_pow_left hT' 3
      _ = 125 * (G^[8] n) ^ 3 := by ring
      _ ≤ 1000 * (G^[8] n) ^ 3 := by omega
  have htwo : 2 ^ (8 * (n + 1)) ≤ G^[4] n :=
    (matrix_linear_le_lem_76 hG _ _).trans (app 3 _ (up 2 _ le_rfl (by linarith [ge 2, matrix_linear_mem_of_mvpoly_poly_lem_134 2 le_rfl, convexMeasureDef_696 2 le_rfl])))
  have log_height_le_lem_26 : (16 * (n + 1) + 1) ^ 2 ^ (8 * (n + 1)) ≤ G^[9] n :=
    ((matrix_linear_le_lem_76 hG _ _).trans (app 5 _ (up 4 _ (by norm_num)
      (by linarith [ge 4, matrix_linear_mem_of_mvpoly_poly_lem_134 4 (by norm_num), convexMeasureDef_696 4 (by norm_num)])))).trans (mono 6 9 (by norm_num))
  apply up 9 _ (by norm_num)
  have h₉ := matrix_linear_mem_of_mvpoly_poly_lem_134 9 (by norm_num)
  calc 204 * (16 * (n + 1) + 1) ^ 2 ^ (8 * (n + 1)) * (2 * T + 1) ^ 3
      ≤ 204 * G^[9] n * G^[9] n := Nat.mul_le_mul (Nat.mul_le_mul_left _ log_height_le_lem_26) h_step_hyp_36490
    _ = 204 * (1 * (G^[9] n) ^ 2) := by ring
    _ ≤ 204 * (G^[9] n * (G^[9] n) ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ 1000 * (G^[9] n) ^ 3 := by ring_nf; omega

theorem core_arithmetic_eq_lem_22840 : IsPolynomialRingsLePred70 := by
  intro G G' hlift n
  have hG := hlift.1
  unfold coreArithmeticDef_2884
  rw [core_arithmetic_eq_lem_18014]
  have hcast : ∀ D T : ℕ, (204 : ℝ) * (D : ℝ) * (2 * (T : ℝ) + 1) ^ 3 = ((204 * D * (2 * T + 1) ^ 3 : ℕ) : ℝ) := by
    intro D T
    push_cast
    ring
  rw [hcast, Nat.ceil_natCast]
  calc 204 * (16 * (n + 1) + 1) ^ 2 ^ (8 * (n + 1)) * (2 * expDef_58 G (1 / ((n : ℝ) + 1) / 8) + 1) ^ 3
      ≤ G^[10] n := artin_galois_le_lem_1264 hG n _ (core_arithmetic_le_lem_2906 n)
    _ ≤ G^[99] n := mono_le_lem_44 hG n (by norm_num)
    _ ≤ G' n := hlift.2 n

end Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
