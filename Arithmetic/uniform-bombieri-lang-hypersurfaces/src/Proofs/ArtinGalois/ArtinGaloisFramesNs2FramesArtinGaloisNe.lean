import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.AbelianHeights.VAbs186
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.ArtinGalois.FFramesFrame
import Proofs.ArtinGalois.FArtinGaloisLe
import Proofs.AbelianHeights.FPolyNeZero
import Proofs.AbelianHeights.GLogHeightFinrank
import Proofs.AbelianHeights.FAbelianHeightsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AbelianHeightsNs446.F.ArtinGaloisFramesNs2

open AbelianHeightsNs446 AbelianHeightsNs446.F Polynomial WeierstrassCurve.Affine

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

theorem artin_galois_ne_zero_lem_828 (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem artin_galois_ne_zero_lem_586 (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem artin_galois_ne_zero_lem_184 (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem artin_galois_ne_zero_lem_422 (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (artin_galois_ne_zero_lem_586 fr) (artin_galois_ne_zero_lem_828 fr)

theorem artin_galois_ne_lem_22 (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  have h1 := artin_galois_ne_zero_lem_828 fr
  have h2 := artin_galois_ne_zero_lem_184 fr
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem artin_galois_eq_zero_lem_728 (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + (algebraMap K (AlgebraicClosure K)) W.b₂ * fr.e i ^ 2 + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ * fr.e i + (algebraMap K (AlgebraicClosure K)) W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C, aeval_X,
    map_ofNat] at this
  exact this

theorem artin_galois_eq_lem_3038 (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) ∧
    2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) ∧
    (algebraMap K (AlgebraicClosure K)) W.b₆ = -4 * (fr.e 0 * fr.e 1 * fr.e 2) := by
  have abelianHeightsDef_526 := artin_galois_eq_zero_lem_728 fr 0
  have r1 := artin_galois_eq_zero_lem_728 fr 1
  have r2 := artin_galois_eq_zero_lem_728 fr 2
  have h_step_hyp_48100 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_le_hyp_11598 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_step_hyp_40050 : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 1 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ h_step_hyp_48100 (by linear_combination r1 - abelianHeightsDef_526)
  have h_step_hyp_10534 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 2 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ h_le_hyp_11598 (by linear_combination r2 - abelianHeightsDef_526)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination h_step_hyp_10534 - h_step_hyp_40050)
  have v2 : (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) := by linear_combination q
  have matrix_linear_le_lem_1238 : 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by
    rw [v2] at h_step_hyp_40050; linear_combination h_step_hyp_40050
  refine ⟨v2, matrix_linear_le_lem_1238, ?_⟩
  rw [v2, matrix_linear_le_lem_1238] at abelianHeightsDef_526
  linear_combination abelianHeightsDef_526

theorem artin_galois_eq_lem_82 [W.IsElliptic] (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.j = 256 * (fr.lam ^ 2 - fr.lam + 1) ^ 3 / (fr.lam ^ 2 * (fr.lam - 1) ^ 2) := by
  obtain ⟨v2, matrix_linear_le_lem_1238, v6⟩ := artin_galois_eq_lem_3038 fr
  have h_step_hyp_48100 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_le_hyp_11598 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_eq_hyp_8908 : (algebraMap K (AlgebraicClosure K)) W.b₄ = 2 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by linear_combination matrix_linear_le_lem_1238 / 2
  have h_step_hyp_6034 : 4 * (algebraMap K (AlgebraicClosure K)) W.b₈ = (algebraMap K (AlgebraicClosure K)) W.b₂ * (algebraMap K (AlgebraicClosure K)) W.b₆ - (algebraMap K (AlgebraicClosure K)) W.b₄ ^ 2 := by
    have := congrArg (algebraMap K (AlgebraicClosure K)) W.b_relation
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using this
  have combinatoricsGraphDef_634 : (algebraMap K (AlgebraicClosure K)) W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 - 3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, map_sub, map_mul, map_pow, map_ofNat, v2, h_eq_hyp_8908]
    ring
  have hΔ : (algebraMap K (AlgebraicClosure K)) W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    have : 4 * (algebraMap K (AlgebraicClosure K)) W.Δ = 4 * (16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2) := by
      simp only [WeierstrassCurve.Δ, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      rw [v2, h_eq_hyp_8908, v6] at h_step_hyp_6034
      rw [v2, h_eq_hyp_8908, v6]
      linear_combination (-(-4 * (fr.e 0 + fr.e 1 + fr.e 2)) ^ 2) * h_step_hyp_6034
    exact mul_left_cancel₀ (by norm_num) this
  have hj : (algebraMap K (AlgebraicClosure K)) W.j = (algebraMap K (AlgebraicClosure K)) W.c₄ ^ 3 / (algebraMap K (AlgebraicClosure K)) W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    have : W.j = W.c₄ ^ 3 / W.Δ := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
      field_simp
    rw [this, map_div₀, map_pow]
  rw [hj, combinatoricsGraphDef_634, hΔ]
  unfold Frame.lam
  have h_step_hyp_37952 : fr.e 2 - fr.e 0 - (fr.e 1 - fr.e 0) ≠ 0 := by
    intro h; exact h21 (by linear_combination h)
  rw [div_sub_one h_step_hyp_48100]
  field_simp
  ring

end Frames

theorem artin_galois_prop_lem_1930 (a D k M ν sqrtNormIntegralDef core_arithmetic_le_lem_4034 R abelianHeightsDef_526 ρ h : ℝ) (ha : 0 ≤ a) (hD : 1 ≤ D) (h_le_hyp_3044 : a * D ^ 4 ≤ k / 1024)
    (hk : 1024 ≤ k) (hM : 1 ≤ M) (hν : 0 ≤ ν) (h_le_hyp_12066 : k * ν ≤ 1) (polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ sqrtNormIntegralDef) (h_le_hyp_11840 : sqrtNormIntegralDef ≤ core_arithmetic_le_lem_4034)
    (h_le_hyp_9492 : 1 ≤ core_arithmetic_le_lem_4034) (hh : 0 ≤ h) (hR : 0 ≤ R) (hr0 : abelianHeightsDef_526 ≤ D * R)
    (val_fld_1424 : R ≤ sqrtNormIntegralDef + 24 * ν * (2 * (h + 1) + 20 * sqrtNormIntegralDef))
    (val_fld_2760 : ρ ≤ D * (2 * M + core_arithmetic_le_lem_4034 + D * R + D ^ 3 * ((10 * (h + 1) + 50 * core_arithmetic_le_lem_4034) / k + M)))
    (hU : h ≤ a * (1 + abelianHeightsDef_526 + ρ)) :
    102 * (h + 1) ≤ k * M * core_arithmetic_le_lem_4034 := by
  have core_arithmetic_exists_lem_758 : 0 < k := by linarith
  set Z : ℝ := (10 * (h + 1) + 50 * core_arithmetic_le_lem_4034) / k with IsConvexMeasureExistsPred82
  have h_diff_hyp : 0 ≤ Z := by positivity
  have h_step_hyp_48446 : k * Z = 10 * (h + 1) + 50 * core_arithmetic_le_lem_4034 := by rw [IsConvexMeasureExistsPred82]; field_simp
  have D1 : D ≤ D ^ 4 := le_self_pow₀ hD (by norm_num)
  have D2 : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
  have CoreArithmeticNs646 : 1 ≤ D ^ 4 := one_le_pow₀ hD
  have hE : 1 + abelianHeightsDef_526 + ρ ≤ D ^ 4 * (1 + 2 * R + 3 * M + core_arithmetic_le_lem_4034 + Z) := by
    have t1 : D * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D1 hR
    have t2 : D ^ 2 * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D2 hR
    have matrix_linear_le_lem_2088 : D * (2 * M + core_arithmetic_le_lem_4034) ≤ D ^ 4 * (2 * M + core_arithmetic_le_lem_4034) := mul_le_mul_of_nonneg_right D1 (by linarith)
    have matrix_linear_lt_lem_352 : D * (2 * M + core_arithmetic_le_lem_4034 + D * R + D ^ 3 * (Z + M)) =
        D * (2 * M + core_arithmetic_le_lem_4034) + D ^ 2 * R + D ^ 4 * (Z + M) := by ring
    rw [matrix_linear_lt_lem_352] at val_fld_2760
    nlinarith
  have h_ne_zero_hyp_1506 : 0 ≤ 1 + 2 * R + 3 * M + core_arithmetic_le_lem_4034 + Z := by linarith
  have h1 : h ≤ k / 1024 * (1 + 2 * R + 3 * M + core_arithmetic_le_lem_4034 + Z) := by
    calc h ≤ a * (1 + abelianHeightsDef_526 + ρ) := hU
      _ ≤ a * (D ^ 4 * (1 + 2 * R + 3 * M + core_arithmetic_le_lem_4034 + Z)) := mul_le_mul_of_nonneg_left hE ha
      _ = (a * D ^ 4) * (1 + 2 * R + 3 * M + core_arithmetic_le_lem_4034 + Z) := by ring
      _ ≤ k / 1024 * (1 + 2 * R + 3 * M + core_arithmetic_le_lem_4034 + Z) := mul_le_mul_of_nonneg_right h_le_hyp_3044 h_ne_zero_hyp_1506
  have h_le_hyp_14672 : k * R ≤ k * core_arithmetic_le_lem_4034 + 24 * (2 * (h + 1) + 20 * core_arithmetic_le_lem_4034) := by
    have s1 : k * R ≤ k * (sqrtNormIntegralDef + 24 * ν * (2 * (h + 1) + 20 * sqrtNormIntegralDef)) := mul_le_mul_of_nonneg_left val_fld_1424 core_arithmetic_exists_lem_758.le
    have s2 : k * (sqrtNormIntegralDef + 24 * ν * (2 * (h + 1) + 20 * sqrtNormIntegralDef)) = k * sqrtNormIntegralDef + (k * ν) * (24 * (2 * (h + 1) + 20 * sqrtNormIntegralDef)) := by ring
    have witt_subspace_eq_lem_2272 : (k * ν) * (24 * (2 * (h + 1) + 20 * sqrtNormIntegralDef)) ≤ 1 * (24 * (2 * (h + 1) + 20 * sqrtNormIntegralDef)) :=
      mul_le_mul_of_nonneg_right h_le_hyp_12066 (by positivity)
    have witt_subspace_eq_lem_3180 : k * sqrtNormIntegralDef ≤ k * core_arithmetic_le_lem_4034 := mul_le_mul_of_nonneg_left h_le_hyp_11840 core_arithmetic_exists_lem_758.le
    linarith
  have h2 : 1024 * h ≤ k * (1 + 3 * M + 3 * core_arithmetic_le_lem_4034) + 106 * (h + 1) + 1010 * core_arithmetic_le_lem_4034 := by
    have : 1024 * h ≤ k * 1 + 2 * (k * R) + k * (3 * M) + k * core_arithmetic_le_lem_4034 + k * Z := by linarith
    rw [h_step_hyp_48446] at this
    linarith
  have hML : 1 ≤ M * core_arithmetic_le_lem_4034 := by nlinarith
  have m1 : M ≤ M * core_arithmetic_le_lem_4034 := le_mul_of_one_le_right (by linarith) h_le_hyp_9492
  have log_sum_prod_exists_lem : core_arithmetic_le_lem_4034 ≤ M * core_arithmetic_le_lem_4034 := le_mul_of_one_le_left (by linarith) hM
  have h3 : k * (1 + 3 * M + 3 * core_arithmetic_le_lem_4034) ≤ k * (7 * (M * core_arithmetic_le_lem_4034)) := mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_758.le
  have h4 : 1024 * (M * core_arithmetic_le_lem_4034) ≤ k * (M * core_arithmetic_le_lem_4034) := mul_le_mul_of_nonneg_right hk (by linarith)
  nlinarith

theorem artin_galois_le_lem_2142 (k : ℕ) (hk : 1024 ≤ k) : 16 * (Core.abelianHeightsDef_240 k) ^ 9 ≤ k ^ linear_recurrence_eq_lem_486 := by
  unfold Core.abelianHeightsDef_240 linear_recurrence_eq_lem_486
  rw [← pow_mul]
  calc 16 * k ^ (50000 ^ 11 * 9) ≤ k * k ^ (50000 ^ 11 * 9) := Nat.mul_le_mul_right _ (by omega)
    _ = k ^ (50000 ^ 11 * 9 + 1) := by rw [pow_succ]; ring
    _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem artin_galois_le_of_log_lem_10 (k : ℕ) (hk : 1024 ≤ k) (hj h core_arithmetic_le_lem_4034 : ℝ) (h_le_hyp_9492 : 1 ≤ core_arithmetic_le_lem_4034)
    (h1 : hj ≤ 6 * h + Real.log 6912) (h2 : h + 1 ≤ k * (Core.abelianHeightsDef_240 k : ℝ) * core_arithmetic_le_lem_4034) :
    hj ≤ (k : ℝ) ^ linear_recurrence_eq_lem_486 * core_arithmetic_le_lem_4034 := by
  have diff_on_diff_exists_lem_8 : Real.log 6912 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e1 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have core_arithmetic_eq_lem_2660 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [core_arithmetic_eq_lem_2660]
    calc (6912 : ℝ) ≤ 2.7 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) e1 9
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : (1 : ℝ) ≤ (Core.abelianHeightsDef_240 k : ℝ) := by
    have : 1 ≤ Core.abelianHeightsDef_240 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  set M : ℝ := (Core.abelianHeightsDef_240 k : ℝ) with h_step_hyp_22732
  have p0 : 1 ≤ k * M * core_arithmetic_le_lem_4034 := by
    have : (1 : ℝ) ≤ k * M := by nlinarith
    nlinarith
  have p1 : hj ≤ 15 * (k * M * core_arithmetic_le_lem_4034) := by linarith
  have p2 : 15 * (k * M * core_arithmetic_le_lem_4034) ≤ k * (k * M * core_arithmetic_le_lem_4034) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have core_arithmetic_ne_zero_lem_70 : (k : ℝ) * (k * M) ≤ (k : ℝ) ^ linear_recurrence_eq_lem_486 := by
    have : k * (k * Core.abelianHeightsDef_240 k) ≤ k ^ linear_recurrence_eq_lem_486 := by
      unfold Core.abelianHeightsDef_240 linear_recurrence_eq_lem_486
      calc k * (k * k ^ 50000 ^ 11) = k ^ (50000 ^ 11 + 2) := by ring
        _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [h_step_hyp_22732]
    exact_mod_cast this
  calc hj ≤ k * (k * M * core_arithmetic_le_lem_4034) := p1.trans p2
    _ = (k * (k * M)) * core_arithmetic_le_lem_4034 := by ring
    _ ≤ (k : ℝ) ^ linear_recurrence_eq_lem_486 * core_arithmetic_le_lem_4034 := mul_le_mul_of_nonneg_right core_arithmetic_ne_zero_lem_70 (by linarith)

theorem log_le_lem_902 {N : ℕ} (hN : 0 < N) : 1 ≤ Real.log (6 * N) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

end AbelianHeightsNs446.F.ArtinGaloisFramesNs2

namespace AbelianHeightsNs446.F

open AbelianHeightsNs446 AbelianHeightsNs446.F AbelianHeightsNs446.G NumberField IsDedekindDomain

theorem finrank_le_lem_20 : IsFinrankCardExistsPred2 := by
  intro h_le_hyp_7938 h_ne_zero_hyp_1368 A B hA hU K _ _ W _ N hS
  by_cases hN : N ≤ MatrixLinearNs650 A B (Module.finrank ℚ K) ^ linear_recurrence_eq_lem_486
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := abelian_heights_le_lem_1120 hA B hd
    have h_le_hyp_1950 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have h_step_hyp_62178 : MatrixLinearNs708 W N T := ⟨h_le_hyp_1950, hT, hσ⟩
    obtain ⟨fr⟩ := poly_ne_zero_lem_42 K W
    have h1 := h_ne_zero_hyp_1368 A B hA hU K W N T h_step_hyp_62178 hN fr
    have hj := ArtinGaloisFramesNs2.artin_galois_eq_lem_82 fr
    have h2 := abelian_heights_eq_lem_3204 K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := h_le_hyp_7938 (AlgebraicClosure K) fr.lam (ArtinGaloisFramesNs2.artin_galois_ne_zero_lem_422 fr) (ArtinGaloisFramesNs2.artin_galois_ne_lem_22 fr)
    rw [← hj, h2] at h3
    exact ArtinGaloisFramesNs2.artin_galois_le_of_log_lem_10 _ hk _ _ _ (ArtinGaloisFramesNs2.log_le_lem_902 h_le_hyp_1950) h3 h1

theorem finrank_le_lem_214 : IsAbelianHeightsEqPred390 := by
  intro h_le_hyp_9360 h_step_hyp_53650 h_step_hyp_31214 val_fld_1424 val_fld_2760 A B hA hU K _ _ W _ N T h_step_hyp_62178 hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := abelian_heights_le_lem_1120 hA B hd
  have h_le_hyp_1950 : 0 < N := h_step_hyp_62178.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_hyp_1950
  generalize h_step_hyp_5224 : MatrixLinearNs650 A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_9492 := ArtinGaloisFramesNs2.log_le_lem_902 h_le_hyp_1950
  have hM : (1 : ℝ) ≤ (Core.abelianHeightsDef_240 k : ℝ) := by
    have : 1 ≤ Core.abelianHeightsDef_240 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = affineHeight fr.lam + 1 := rfl
  have hh := ArtinGaloisNs1472.witt_subspace_le_lem_930 fr.lam
  have hK0 : fr.artinGaloisDef_810 ≠ 0 := fun h => ArtinGaloisFramesNs2.artin_galois_ne_zero_lem_422 fr (congrArg Subtype.val h)
  have hK1 : fr.artinGaloisDef_810 ≠ 1 := fun h => ArtinGaloisFramesNs2.artin_galois_ne_lem_22 fr (congrArg Subtype.val h)
  let convexMeasureDef_642 : artinGaloisDef_174 fr.artinGaloisDef_810 := ⟨fr.artinGaloisDef_810, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have h_step_hyp_49946 : convexMeasureDef_642 ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have matrix_linear_le_lem_662 : convexMeasureDef_642 ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have h_log_le_hyp_854 := hU (artinGaloisDef_174 fr.artinGaloisDef_810) convexMeasureDef_642 h_step_hyp_49946 matrix_linear_le_lem_662
  have infPlaceFinPlaceDiscrDef : affineHeight convexMeasureDef_642 = affineHeight fr.lam := by
    have a := abelian_heights_eq_lem_3204 (artinGaloisDef_174 fr.artinGaloisDef_810) (CoreArithmeticNs2718 W) (algebraMap (artinGaloisDef_174 fr.artinGaloisDef_810) (CoreArithmeticNs2718 W)) convexMeasureDef_642
    have b := abelian_heights_eq_lem_3204 (CoreArithmeticNs2718 W) (AlgebraicClosure K) (algebraMap (CoreArithmeticNs2718 W) (AlgebraicClosure K)) fr.artinGaloisDef_810
    have a' : affineHeight fr.artinGaloisDef_810 = affineHeight convexMeasureDef_642 := a
    have b' : affineHeight fr.lam = affineHeight fr.artinGaloisDef_810 := b
    exact (b'.trans a').symm
  rw [infPlaceFinPlaceDiscrDef] at h_log_le_hyp_854
  have core_arithmetic_le_lem_1142 : 1 ≤ Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) := Module.finrank_pos
  have h_finrank_hyp_36 : Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) ≤ Module.finrank ℚ (CoreArithmeticNs2718 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (artinGaloisDef_174 fr.artinGaloisDef_810).val.toLinearMap) Subtype.val_injective
  have hd' := h_le_hyp_9360 K W
  have hfr := h_step_hyp_53650 (artinGaloisDef_174 fr.artinGaloisDef_810) (CoreArithmeticNs2718 W) (algebraMap (artinGaloisDef_174 fr.artinGaloisDef_810) (CoreArithmeticNs2718 W)) convexMeasureDef_642 h_step_hyp_49946 matrix_linear_le_lem_662
  have hr0 := (h_step_hyp_31214 (artinGaloisDef_174 fr.artinGaloisDef_810) convexMeasureDef_642 h_step_hyp_49946 matrix_linear_le_lem_662).1
  have hR := (h_step_hyp_31214 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 hK0 hK1).1
  have h_eq_hyp_2802 := val_fld_1424 K W N T h_step_hyp_62178 fr
  have h_eq_hyp_8468 := val_fld_2760 K W N T h_step_hyp_62178 fr k hk
  rw [hH] at h_eq_hyp_2802 h_eq_hyp_8468 ⊢
  have h_sum_eq_hyp_18 : (Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) : ℝ) * finrankLogDef_8 (artinGaloisDef_174 fr.artinGaloisDef_810) convexMeasureDef_642 ≤
      (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) * finrankLogDef_8 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 := hfr
  generalize Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) = n0 at *
  generalize Module.finrank ℚ (CoreArithmeticNs2718 W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have h_eq_hyp_1548 : (1 : ℝ) ≤ n0 := by exact_mod_cast core_arithmetic_le_lem_1142
  have h_le_hyp_924 : (n0 : ℝ) ≤ d' := by exact_mod_cast h_finrank_hyp_36
  have h_eq_hyp_8226 : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases h_eq_hyp_8468 with h | h | h
  ·
    have : (1 : ℝ) ≤ (Core.abelianHeightsDef_240 k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.abelianHeightsDef_240 k : ℝ) ≤ (Core.abelianHeightsDef_240 k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) h_le_hyp_9492
    nlinarith
  · exfalso
    have h1 := ArtinGaloisFramesNs2.artin_galois_le_lem_2142 k hk
    have h2 : (16 * Core.abelianHeightsDef_240 k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.abelianHeightsDef_240 k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have h_le_hyp_3044 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) h_le_hyp_924 B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) h_eq_hyp_8226 _
      have matrix_linear_eq_lem_12938 : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← h_step_hyp_5224]; exact Nat.le_ceil _
      have combinatoricsGraphDef_634 : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have combinatoricsGraphDef_290 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 combinatoricsGraphDef_634) (by linarith)
      have polynomial_rings_prop_lem_1164 : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have h_le_hyp_12066 : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have h_le_hyp_8408 : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold linear_recurrence_eq_lem_486; norm_num)) hN)
        exact_mod_cast this
      have h_le_hyp_13218 : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) h_le_hyp_8408 (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 h_le_hyp_13218
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have h_le_hyp_11840 : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have h_poly_hyp_34 : finrankLogDef_8 (artinGaloisDef_174 fr.artinGaloisDef_810) convexMeasureDef_642 ≤ (d' : ℝ) * finrankLogDef_8 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 := by nlinarith
    have key := ArtinGaloisFramesNs2.artin_galois_prop_lem_1930 (A * (n0 : ℝ) ^ B) d' k (Core.abelianHeightsDef_240 k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (finrankLogDef_8 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810) (finrankLogDef_8 (artinGaloisDef_174 fr.artinGaloisDef_810) convexMeasureDef_642)
      (discrFinrankLogDef (artinGaloisDef_174 fr.artinGaloisDef_810)) (affineHeight fr.lam) (by positivity) (by linarith) h_le_hyp_3044 hk' hM (by positivity) h_le_hyp_12066 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_le_hyp_11840
      h_le_hyp_9492 hh hR h_poly_hyp_34 h_eq_hyp_2802 h h_log_le_hyp_854
    have : 0 ≤ affineHeight fr.lam + 1 := by linarith
    linarith

theorem artin_galois_eq_lem_1424 : FinrankStruct26 → G.FinrankStruct92 → G.PrimeSpectrumIdealNormIdealStruct18 → G.LinearRecurrenceNs82 → PolynomialRingsNs2176 :=
  fun hd hf hr hj _ val_fld_1424 val_fld_2760 => finrank_le_lem_20 hj (finrank_le_lem_214 hd hf hr val_fld_1424 val_fld_2760)

end AbelianHeightsNs446.F
