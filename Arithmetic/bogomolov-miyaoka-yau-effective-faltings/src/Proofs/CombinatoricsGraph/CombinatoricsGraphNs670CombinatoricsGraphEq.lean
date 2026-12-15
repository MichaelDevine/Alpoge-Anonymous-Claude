import Mathlib

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CoreArithmeticNs2700.CombinatoricsGraphNs670

private theorem combinatorics_graph_eq_of_norm_lem_6 {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    Summable fun k : ℕ => c k * s ^ k := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖s‖ ^ k)
    (summable_geometric_of_lt_one (norm_nonneg _) hs) (fun k => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hc k)

private theorem coeff_prop_of_sum_lem_4 {a : ℕ} {y : ℂ⸨X⸩} (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) {s : ℂ}
    (hs : s ≠ 0) :
    ∑' n : ℤ, y.coeff n * s ^ n = s ^ (-(a : ℤ)) * ∑' k : ℕ, y.coeff ((k : ℤ) - a) * s ^ k := by
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - a := by
    intro i j hij
    simpa using hij
  rw [← hinj.tsum_eq, ← tsum_mul_left]
  · congr 1
    ext k
    rw [sub_eq_neg_add, zpow_add₀ hs, zpow_natCast]
    ring
  · intro n hn
    have hn' : y.coeff n ≠ 0 := left_ne_zero_of_mul hn
    have : -(a : ℤ) ≤ n := by
      by_contra h
      exact hn' (hy0 n (lt_of_not_ge h))
    refine ⟨(n + a).toNat, ?_⟩
    simp only
    rw [Int.toNat_of_nonneg (by omega)]
    ring

private theorem norm_sum_le_lem_156 {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    ‖(∑' k : ℕ, c k * s ^ k) - c 0‖ ≤ ‖s‖ / (1 - ‖s‖) := by
  have hsum := combinatorics_graph_eq_of_norm_lem_6 hc hs
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, add_sub_cancel_left]
  have hg : HasSum (fun k : ℕ => ‖s‖ * ‖s‖ ^ k) (‖s‖ * (1 - ‖s‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hs).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (div_eq_mul_inv _ _).symm)
  rw [norm_mul, norm_pow, pow_succ']
  calc ‖c (k + 1)‖ * (‖s‖ * ‖s‖ ^ k) ≤ 1 * (‖s‖ * ‖s‖ ^ k) := by
        gcongr
        exact hc _
    _ = ‖s‖ * ‖s‖ ^ k := one_mul _

private theorem norm_le_of_sum_lem_8 {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s t : ℂ}
    (hs : ‖s‖ ≤ 1 / 20) (ht : ‖t‖ ≤ 1 / 20) :
    ‖(∑' k : ℕ, c k * s ^ k) - ∑' k : ℕ, c k * t ^ k‖ ≤ 10 / 9 * ‖s - t‖ := by
  have hs1 : ‖s‖ < 1 := by linarith
  have core_arithmetic_eq_lem_1284 : ‖t‖ < 1 := by linarith
  have hS := combinatorics_graph_eq_of_norm_lem_6 hc hs1
  have hT := combinatorics_graph_eq_of_norm_lem_6 hc core_arithmetic_eq_lem_1284
  rw [hS.tsum_eq_zero_add, hT.tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  rw [add_sub_add_left_eq_sub,
    ← ((summable_nat_add_iff 1).mpr hS).tsum_sub ((summable_nat_add_iff 1).mpr hT)]
  have hg : HasSum (fun k : ℕ => ‖s - t‖ * (1 / 10 : ℝ) ^ k) (‖s - t‖ * (1 - 1 / 10)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (by ring))
  rw [← mul_sub, norm_mul, ← geom_sum₂_mul, norm_mul]
  have h_eq_hyp_9550 : ‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 10 : ℝ) ^ k := by
    refine (norm_sum_le _ _).trans ?_
    have h_abs_hyp_36 : ∀ i ∈ Finset.range (k + 1), ‖s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 20 : ℝ) ^ k := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖s‖ ^ i * ‖t‖ ^ (k + 1 - 1 - i) ≤ (1 / 20 : ℝ) ^ i * (1 / 20 : ℝ) ^ (k + 1 - 1 - i) := by
            gcongr
        _ = (1 / 20 : ℝ) ^ k := by
            rw [← pow_add]
            congr 1
            omega
    refine (Finset.sum_le_card_nsmul _ _ _ h_abs_hyp_36).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    calc ((k + 1 : ℕ) : ℝ) * (1 / 20 : ℝ) ^ k ≤ 2 ^ k * (1 / 20 : ℝ) ^ k := by gcongr
      _ = (1 / 10 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  calc ‖c (k + 1)‖ * (‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ * ‖s - t‖)
      ≤ 1 * ((1 / 10 : ℝ) ^ k * ‖s - t‖) := by
        gcongr
        exact hc _
    _ = ‖s - t‖ * (1 / 10 : ℝ) ^ k := by ring

theorem coeff_ne_zero_of_norm_lem {k : ℕ} {z : ℂ⸨X⸩} (hz : z.coeff (-(k : ℤ)) = 1) (h_step_hyp_21172 : ∀ n < -(k : ℤ), z.coeff n = 0)
    (matrix_linear_eq_lem_13028 : ∀ n, ‖z.coeff n‖ ≤ 1) {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 2) :
    ∑' n : ℤ, z.coeff n * s ^ n ≠ 0 := by
  rw [coeff_prop_of_sum_lem_4 h_step_hyp_21172 hs0]
  refine mul_ne_zero (zpow_ne_zero _ hs0) fun h0 => ?_
  have hb := norm_sum_le_lem_156 (c := fun j : ℕ => z.coeff ((j : ℤ) - k)) (fun j => matrix_linear_eq_lem_13028 _)
    (s := s) (by linarith)
  simp only [Nat.cast_zero, zero_sub, hz] at hb
  rw [h0, zero_sub, norm_neg, norm_one] at hb
  have hpos : 0 < 1 - ‖s‖ := by linarith
  rw [le_div_iff₀ hpos] at hb
  linarith

theorem schemes_curves_eq_of_ideal_lem_188 {a : ℕ} {y z : ℂ⸨X⸩} (hy : y.coeff (-(a : ℤ)) = 1)
    (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) (hz : z.coeff (-((a + 1 : ℕ) : ℤ)) = 1)
    (h_step_hyp_21172 : ∀ n < -((a + 1 : ℕ) : ℤ), z.coeff n = 0) (hy1 : ∀ n, ‖y.coeff n‖ ≤ 1)
    (matrix_linear_eq_lem_13028 : ∀ n, ‖z.coeff n‖ ≤ 1) {s t : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 20) (matrix_linear_exists_lem_1318 : t ≠ 0)
    (ht : ‖t‖ < 1 / 20)
    (h : (∑' n : ℤ, y.coeff n * s ^ n) * (∑' n : ℤ, z.coeff n * t ^ n) =
      (∑' n : ℤ, y.coeff n * t ^ n) * (∑' n : ℤ, z.coeff n * s ^ n)) : s = t := by
  set ideal_norm_ideal_iff_lem : ℕ → ℂ := fun j => y.coeff ((j : ℤ) - a) with h_mem_hyp_4048
  set submoduleDef_248 : ℕ → ℂ := fun j => z.coeff ((j : ℤ) - ((a + 1 : ℕ) : ℤ)) with hcz
  have h_abs_le_hyp_116 : ∀ j, ‖ideal_norm_ideal_iff_lem j‖ ≤ 1 := fun j => hy1 _
  have h_step_hyp_48008 : ∀ j, ‖submoduleDef_248 j‖ ≤ 1 := fun j => matrix_linear_eq_lem_13028 _
  have h_step_hyp_59008 : ideal_norm_ideal_iff_lem 0 = 1 := by simp [h_mem_hyp_4048, hy]
  have h_step_hyp_1070 : submoduleDef_248 0 = 1 := by simp only [hcz, Nat.cast_zero, zero_sub]; exact hz
  rw [coeff_prop_of_sum_lem_4 hy0 hs0, coeff_prop_of_sum_lem_4 hy0 matrix_linear_exists_lem_1318, coeff_prop_of_sum_lem_4 h_step_hyp_21172 hs0,
    coeff_prop_of_sum_lem_4 h_step_hyp_21172 matrix_linear_exists_lem_1318] at h
  set wittSubspaceDef_116 := ∑' k : ℕ, ideal_norm_ideal_iff_lem k * s ^ k
  set IsMatrixLinearExistsPred544 := ∑' k : ℕ, ideal_norm_ideal_iff_lem k * t ^ k
  set PolynomialRingsNs988 := ∑' k : ℕ, submoduleDef_248 k * s ^ k
  set IsArtinGaloisMemPred14 := ∑' k : ℕ, submoduleDef_248 k * t ^ k
  have log_height_finrank_log_le_lem_8 : s ^ (-(a : ℤ)) = s * s ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ hs0]; congr 1; push_cast; ring
  have h_step_hyp_18114 : t ^ (-(a : ℤ)) = t * t ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ matrix_linear_exists_lem_1318]; congr 1; push_cast; ring
  rw [log_height_finrank_log_le_lem_8, h_step_hyp_18114] at h
  have hu : s ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hs0
  have core_arithmetic_eq_lem_15176 : t ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ matrix_linear_exists_lem_1318
  have key : s * wittSubspaceDef_116 * IsArtinGaloisMemPred14 = t * IsMatrixLinearExistsPred544 * PolynomialRingsNs988 := by
    have : s ^ (-((a + 1 : ℕ) : ℤ)) * t ^ (-((a + 1 : ℕ) : ℤ)) * (s * wittSubspaceDef_116 * IsArtinGaloisMemPred14 - t * IsMatrixLinearExistsPred544 * PolynomialRingsNs988) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (mul_ne_zero hu core_arithmetic_eq_lem_15176)
    · exact sub_eq_zero.mp h1
  have hs' : ‖s‖ ≤ 1 / 20 := hs.le
  have ht' : ‖t‖ ≤ 1 / 20 := ht.le
  have h_step_hyp_47216 : ∀ w : ℂ, ‖w‖ ≤ 1 / 20 → ‖w‖ / (1 - ‖w‖) ≤ 1 / 19 := by
    intro w hw
    rw [div_le_iff₀ (by linarith)]
    linarith
  have mvpoly_poly_eq_lem_1986 : ‖wittSubspaceDef_116 - 1‖ ≤ 1 / 19 := by
    have := norm_sum_le_lem_156 h_abs_le_hyp_116 (s := s) (by linarith); rw [h_step_hyp_59008] at this
    exact this.trans (h_step_hyp_47216 s hs')
  have polynomial_rings_eq_lem_4406 : ‖IsArtinGaloisMemPred14 - 1‖ ≤ 1 / 19 := by
    have := norm_sum_le_lem_156 h_step_hyp_48008 (s := t) (by linarith); rw [h_step_hyp_1070] at this
    exact this.trans (h_step_hyp_47216 t ht')
  have polynomial_rings_eq_lem_3516 : ‖PolynomialRingsNs988 - 1‖ ≤ 1 / 19 := by
    have := norm_sum_le_lem_156 h_step_hyp_48008 (s := s) (by linarith); rw [h_step_hyp_1070] at this
    exact this.trans (h_step_hyp_47216 s hs')
  have l1 : ‖IsMatrixLinearExistsPred544 - wittSubspaceDef_116‖ ≤ 10 / 9 * ‖s - t‖ := by
    rw [norm_sub_rev]; exact norm_le_of_sum_lem_8 h_abs_le_hyp_116 hs' ht'
  have sqrtNormIntegralDef : ‖PolynomialRingsNs988 - IsArtinGaloisMemPred14‖ ≤ 10 / 9 * ‖s - t‖ := norm_le_of_sum_lem_8 h_step_hyp_48008 hs' ht'
  have h_norm_le_hyp_132 : 18 / 19 ≤ ‖wittSubspaceDef_116‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - wittSubspaceDef_116); simp at this
    rw [norm_sub_rev] at mvpoly_poly_eq_lem_1986; linarith [norm_sub_rev (1 : ℂ) wittSubspaceDef_116]
  have h_norm_le_hyp_168 : ‖wittSubspaceDef_116‖ ≤ 20 / 19 := by
    have := norm_le_insert' wittSubspaceDef_116 1; simp at this; linarith
  have h_norm_le_hyp_62 : 18 / 19 ≤ ‖IsArtinGaloisMemPred14‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - IsArtinGaloisMemPred14); simp at this
    linarith [norm_sub_rev (1 : ℂ) IsArtinGaloisMemPred14]
  have h_norm_le_hyp_34 : ‖PolynomialRingsNs988‖ ≤ 20 / 19 := by
    have := norm_le_insert' PolynomialRingsNs988 1; simp at this; linarith
  have matrixLinearDef_1088 : (s - t) * (wittSubspaceDef_116 * IsArtinGaloisMemPred14) = t * ((IsMatrixLinearExistsPred544 - wittSubspaceDef_116) * PolynomialRingsNs988 + wittSubspaceDef_116 * (PolynomialRingsNs988 - IsArtinGaloisMemPred14)) := by
    linear_combination key
  have hn := congrArg norm matrixLinearDef_1088
  rw [norm_mul, norm_mul, norm_mul] at hn
  have hd : ‖(IsMatrixLinearExistsPred544 - wittSubspaceDef_116) * PolynomialRingsNs988 + wittSubspaceDef_116 * (PolynomialRingsNs988 - IsArtinGaloisMemPred14)‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) * 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 : ‖IsMatrixLinearExistsPred544 - wittSubspaceDef_116‖ * ‖PolynomialRingsNs988‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) :=
      mul_le_mul l1 h_norm_le_hyp_34 (norm_nonneg _) (by positivity)
    have e2 : ‖wittSubspaceDef_116‖ * ‖PolynomialRingsNs988 - IsArtinGaloisMemPred14‖ ≤ 20 / 19 * (10 / 9 * ‖s - t‖) :=
      mul_le_mul h_norm_le_hyp_168 sqrtNormIntegralDef (norm_nonneg _) (by norm_num)
    linarith
  have mvpoly_poly_tot_deg_le_lem_206 : 18 / 19 * (18 / 19) ≤ ‖wittSubspaceDef_116‖ * ‖IsArtinGaloisMemPred14‖ :=
    mul_le_mul h_norm_le_hyp_132 h_norm_le_hyp_62 (by norm_num) (norm_nonneg _)
  have hst : ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) := by
    calc ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ ‖s - t‖ * (‖wittSubspaceDef_116‖ * ‖IsArtinGaloisMemPred14‖) :=
          mul_le_mul_of_nonneg_left mvpoly_poly_tot_deg_le_lem_206 (norm_nonneg _)
      _ = ‖t‖ * ‖(IsMatrixLinearExistsPred544 - wittSubspaceDef_116) * PolynomialRingsNs988 + wittSubspaceDef_116 * (PolynomialRingsNs988 - IsArtinGaloisMemPred14)‖ := hn
      _ ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) :=
          mul_le_mul ht' hd (norm_nonneg _) (by norm_num)
  have : ‖s - t‖ = 0 := by nlinarith [norm_nonneg (s - t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CoreArithmeticNs2700.CombinatoricsGraphNs670
