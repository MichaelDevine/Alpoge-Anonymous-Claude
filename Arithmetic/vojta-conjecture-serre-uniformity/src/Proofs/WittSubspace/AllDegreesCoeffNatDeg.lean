import Proofs.CombinatoricsGraph.AllDegreesCoreArithmetic1018
import Proofs.CoreArithmetic.AllDegreesFormCombinatoricsGraphLe
import Proofs.WittSubspace.AllDegreesFormHelpersPolynomialRingsLe
import Proofs.AbelianHeights.AllDegreesFormFinrankLogLe
import Proofs.PolynomialRings.AllDegreesFormCoeffExists58
import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyLog

namespace Arithmetic2.IntegralPoints.AllDegrees
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70 AllDegreesForm
open Arithmetic2.D.CoreArithmeticNs160 Arithmetic2.D.ConvexMeasureNs2232 Arithmetic2.D.CombinatoricsGraphShiftNs

def coeffNatDegSumDef_2 (a N : ℕ) : ℕ := (coreArithmeticDef_1018 a N 0 + 1) * (64 * (a + N + 2) ^ 8)

theorem witt_subspace_le_lem_1096 (a N : ℕ) :
    2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ coeffNatDegSumDef_2 a N ∧
      coreArithmeticDef_1018 a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ coeffNatDegSumDef_2 a N := by
  set s := a + N + 2 with hs
  have det_eq_lem_132 : 2 ≤ s := by omega
  have hD : N * (a * (N - 1)) ≤ s ^ 3 := by
    calc N * (a * (N - 1)) ≤ s * (s * s) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = s ^ 3 := by ring
  have h_dvd_hyp_98 : 8 ≤ s ^ 3 :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ s ^ 3 := Nat.pow_le_pow_left det_eq_lem_132 3
  have hab : (a + 1) * (N + 1) ≤ s ^ 2 :=
    calc (a + 1) * (N + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
      _ = s ^ 2 := by ring
  have h_step_hyp_20874 : s ^ 3 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_13286 : s ^ 5 ≤ s ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_10968 : s ≤ s ^ 5 := Nat.le_self_pow (by norm_num) s
  have hQ : 2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ 64 * s ^ 8 := by
    have h1 : (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ s ^ 2 * (2 * s ^ 3) :=
      Nat.mul_le_mul hab (by omega)
    have h2 : s ^ 2 * (2 * s ^ 3) = 2 * s ^ 5 := by ring
    omega
  have hc : coeffNatDegSumDef_2 a N = (coreArithmeticDef_1018 a N 0 + 1) * (64 * s ^ 8) := rfl
  rw [hc]
  refine ⟨hQ.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), ?_⟩
  calc coreArithmeticDef_1018 a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ coreArithmeticDef_1018 a N 0 * (64 * s ^ 8) + 64 * s ^ 8 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hQ) (by omega)
    _ = (coreArithmeticDef_1018 a N 0 + 1) * (64 * s ^ 8) := by ring

theorem witt_subspace_eq_lem_2868 : IsMvpolyPolyExistsPred242 coeffNatDegSumDef_2 := by
  intro a N F _ _ G α β lam Λ hD hΛ s t hst
  classical
  set X := polynomialRingsDef_362 G α β lam + finrankLogDef_14 F with h_step_hyp_53260
  set D := N * (a * (N - 1)) with h_step_hyp_8568
  have core_arithmetic_eq_lem_3242 : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have h_ne_zero_hyp_280 := mvpoly_poly_le_lem_134 G α β lam
  have hfe := finrank_log_le_lem_42 (F := F)
  have h_le_hyp_2604 := finrank_le_lem_206 (F := F)
  have hX1 : 1 ≤ X := by linarith
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  have h_log_le_hyp_836 : 0 ≤ Real.log (Module.finrank ℚ F) := Real.log_natCast_nonneg _
  obtain ⟨hc1, norm_le_lem_26⟩ := witt_subspace_le_lem_1096 a N
  set cr := coreArithmeticDef_1018 a N 0 with h_step_hyp_41694
  set Q := 2 + N + (a + 1) * (N + 1) * (D + 4) with h_step_hyp_55996
  have h_abs_le_hyp_30 : (Q : ℝ) ≤ coeffNatDegSumDef_2 a N := by exact_mod_cast hc1
  have h_le_hyp_12920 : (cr : ℝ) * Q + (D + 3) ≤ coeffNatDegSumDef_2 a N := by exact_mod_cast norm_le_lem_26
  have h_le_hyp_5692 : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have h_le_hyp_6862 : 0 ≤ Λ := by rw [hΛ]; positivity
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_log_lt_hyp_34 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases matrix_linear_exists_lem_1318 : t = 0
  · left
    rw [matrix_linear_exists_lem_1318, log_eq_zero_lem_38]
    exact h_le_hyp_6862
  have h_eq_hyp_5818 := CoreArithmeticNs160.deriv_prop_lem_34 hD.form
  have h_le_hyp_10234 := deriv_ne_zero_lem_10 hD
  obtain ⟨j, h_le_hyp_950, h_ne_zero_hyp_424, h_eq_hyp_1886⟩ := log_sum_ne_zero_lem t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (tensor_liouville_le_lem_2 G (derivative G))) (mvpoly_poly_ne_zero_lem_176 h_eq_hyp_5818 h_le_hyp_10234)
  have h_le_hyp_2832 : j ≤ Module.finrank ℚ F + D := h_le_hyp_950.trans (Nat.add_le_add_left (mvpoly_poly_nat_deg_le_lem_22 h_eq_hyp_5818) _)
  have h_mvpoly_poly_hyp_140 : MvPolynomial.eval ![-(j : F), 1] (tensor_liouville_le_lem_2 G (derivative G)) ≠ 0 := by
    rwa [mvpoly_poly_eq_lem_1256] at h_ne_zero_hyp_424
  have hℓ := log_le_lem_1120 core_arithmetic_eq_lem_3242 h_le_hyp_2832
  set ℓ : ℝ := 1 + Real.log (Module.finrank ℚ F) + D with h_step_hyp_52982
  have h_step_hyp_7750 : 0 ≤ ℓ := by positivity
  have h_le_hyp_8916 : ℓ ≤ (1 + D) * X := by
    have : (D : ℝ) ≤ D * X := le_mul_of_one_le_right hD0 hX1
    linarith
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := h_eq_hyp_1886 (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have h_step_hyp_17044 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ matrix_linear_exists_lem_1318]; ring
    rw [e]
    exact mul_ne_zero matrix_linear_exists_lem_1318 hu0
  have h_step_hyp_17588 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff matrix_linear_exists_lem_1318, add_mul, inv_mul_cancel₀ matrix_linear_exists_lem_1318],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := h_eq_hyp_1886 w
    rw [h_step_hyp_17588, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have h_eq_hyp_7622 : AbcStatement.ht t ≤ AbcStatement.ht (t / (1 + (j : F) * t)) + Real.log 2 + Real.log (1 + j) := by
    rw [h_step_hyp_17588, (Arithmetic2.F.finrank_lt_lem_104 F (t⁻¹ + (j : F))).2.2.1]
    have h := log_le_lem_230 (t⁻¹ + (j : F)) j
    rwa [add_sub_cancel_right, (Arithmetic2.F.finrank_lt_lem_104 F t).2.2.1] at h
  obtain ⟨m, hm0, hml, h_tendsto_hyp_40, h_exists_hyp_310, h_step_hyp_14290, h_step_hyp_11832⟩ := coeff_exists_lem_58 witt_subspace_eq_lem_2962 G α β lam
  have hB0 : 0 ≤ polynomialRingsDef_362 G α β lam + 2 * finrankLogDef_14 F := by linarith
  obtain ⟨ArtinGaloisNs1534, α₁, β₁, h_mvpoly_poly_hyp_52, h_step_hyp_24648, h_step_hyp_46990, h_step_hyp_12456, h_eq_hyp_696, h_step_hyp_52604, h_step_hyp_14310, h_log_hyp_264, h_log_hyp_290⟩ :=
    mvpoly_poly_log_height_eq_zero_lem hD hm0 hB0 h_step_hyp_7750 hml h_tendsto_hyp_40 h_exists_hyp_310 h_step_hyp_14290 h_step_hyp_11832 j hℓ
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : ℝ, M = (a + 1) * (N + 1) * (1 + (polynomialRingsDef_362 G α β lam + 2 * finrankLogDef_14 F) + ℓ) :=
    ⟨_, rfl⟩
  rw [← h_step_hyp_22732] at h_eq_hyp_696 h_step_hyp_52604 h_step_hyp_14310 h_log_hyp_264 h_log_hyp_290
  have val_fld_5182 : M ≤ (a + 1) * (N + 1) * (D + 4) * X := by
    have h1 : 1 + (polynomialRingsDef_362 G α β lam + 2 * finrankLogDef_14 F) + ℓ ≤ (D + 4) * X := by linarith
    have h2 : (0 : ℝ) ≤ (a + 1) * (N + 1) := by positivity
    calc M = (a + 1) * (N + 1) * (1 + (polynomialRingsDef_362 G α β lam + 2 * finrankLogDef_14 F) + ℓ) := h_step_hyp_22732
      _ ≤ (a + 1) * (N + 1) * ((D + 4) * X) := mul_le_mul_of_nonneg_left h1 h2
      _ = (a + 1) * (N + 1) * (D + 4) * X := by ring
  have prop_fld_1538 : 0 ≤ M := by rw [h_step_hyp_22732]; positivity
  have h_le_hyp_3318 : ((a + 1) * (N + 1) * (D + 4) : ℝ) * X ≤ Λ := by
    rw [hΛ]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h_abs_le_hyp_30) h_step_hyp_61424
    rw [h_step_hyp_55996]
    push_cast
    linarith
  have h_le_hyp_2354 : M ≤ Λ := val_fld_5182.trans h_le_hyp_3318
  have polynomial_rings_exists_lem_126 : (m : F) ≠ 0 := by exact_mod_cast hm0
  have h_step_hyp_55418 : tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534)) =
      mvpolyPolyDef_1044 (m : F) (j : F) (tensor_liouville_le_lem_2 G (derivative G)) := by
    rw [h_step_hyp_24648]
    exact deriv_eq_lem_178 hD.form.monic _ _
  have matrix_linear_le_lem_662 : MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 := by
    rw [h_step_hyp_55418, mvpoly_poly_eq_lem_1098, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      mvpoly_poly_eq_lem_336 h_eq_hyp_5818]
    exact mul_ne_zero (pow_ne_zero _ polynomial_rings_exists_lem_126) h_mvpoly_poly_hyp_140
  have core_arithmetic_eq_lem_15176 : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have h_mvpoly_poly_hyp_20 : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (tensor_liouville_le_lem_2 G (derivative G)) := by
    rw [h_step_hyp_55418, mvpoly_poly_eq_lem_1098, core_arithmetic_eq_lem_15176, mvpoly_poly_eq_lem_336 h_eq_hyp_5818]
  have matrix_linear_exists_lem_288 : (wittMvpolyPolyDef_48 ArtinGaloisNs1534).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [h_step_hyp_24648, mvpoly_poly_eq_lem_658 hD.form (m : F) (j : F) s t h_step_hyp_17044, hst, mul_zero]
  by_cases hz : MvPolynomial.eval ![1, t] (tensor_liouville_le_lem_2 G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) = 0 := by
      rw [h_mvpoly_poly_hyp_20, hz, mul_zero]
    have witt_subspace_prop_of_mvpoly_poly_lem_138 := combinatorics_graph_prop_of_mvpoly_poly_lem_158 combinatorics_graph_eq_lem_1054 rfl h_step_hyp_46990 (L := M + N) (by linarith)
      (fun i e => (h_eq_hyp_696 i e).trans (by linarith)) h_step_hyp_52604 matrix_linear_le_lem_662 hz' hw'
    have h_mem_hyp_3800 : (coreArithmeticDef_1018 a N (Module.finrank ℚ F) : ℝ) = cr := rfl
    rw [h_mem_hyp_3800] at witt_subspace_prop_of_mvpoly_poly_lem_138
    have hL : 1 + M + N ≤ (Q : ℝ) * X := by
      rw [h_step_hyp_55996]
      push_cast
      have : (N : ℝ) ≤ N * X := le_mul_of_one_le_right val_fld_4070 hX1
      linarith
    have h1 : (cr : ℝ) * (1 + (M + N)) ≤ cr * (Q * X) := by
      rw [← add_assoc]
      exact mul_le_mul_of_nonneg_left hL h_le_hyp_5692
    have h2 : ((cr : ℝ) * Q + (D + 3)) * X ≤ Λ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_right h_le_hyp_12920 h_step_hyp_61424
    have h3 : 2 + ℓ ≤ (D + 3) * X := by linarith
    linarith
  · right
    refine ⟨ArtinGaloisNs1534, α₁, β₁, h_mvpoly_poly_hyp_52, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t),
      { nonneg := h_le_hyp_6862, form := h_step_hyp_46990, size := fun i e => (h_eq_hyp_696 i e).trans h_le_hyp_2354, lead := matrix_linear_le_lem_662, data := h_step_hyp_12456,
        small := ⟨h_step_hyp_14310.trans h_le_hyp_2354, h_log_hyp_264.trans h_le_hyp_2354, fun e => (h_log_hyp_290 e).trans h_le_hyp_2354⟩ }, ?_, matrix_linear_exists_lem_288, ?_, hw'⟩
    · rw [h_mvpoly_poly_hyp_20]
      exact mul_ne_zero (pow_ne_zero _ (div_ne_zero polynomial_rings_exists_lem_126 h_step_hyp_17044)) hz
    · have h_le_hyp_1960 : (0 : ℝ) ≤ cr * Q := by positivity
      have h1 : (D + 3 : ℝ) ≤ coeffNatDegSumDef_2 a      N := by linarith
      have h2 : (D + 3 : ℝ) * X ≤ Λ := by
        rw [hΛ]
        exact mul_le_mul_of_nonneg_right h1  h_step_hyp_61424
      have h3 : Real.log 2 + Real.log (1 +   j) ≤ (D + 3) * X := by linarith
      linarith

end Arithmetic2.IntegralPoints.AllDegrees
