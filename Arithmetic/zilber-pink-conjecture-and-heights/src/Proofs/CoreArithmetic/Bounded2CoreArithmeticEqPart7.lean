import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem core_arithmetic_eq_lem_11358 {L : Type*} [CoreArithmeticExtendNs4 L] (u v : FilteredRingGrading L) :
    u.matrix_linear_eq_lem_3254 ⊞₂ v.matrix_linear_eq_lem_3254 = (u ⊞₂ v).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090,
    FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

private theorem core_arithmetic_le_lem_4688 {A : ConvexMeasureReductionNs} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    norm_integral_eq_of_measurable_lem (y ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + k := by
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  have h₁ : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T) ≤ 1 := by
    have h₂ := (FilteredRingGrading.convex_measure_le_lem_156 T).trans_eq hm
    rw [← FilteredRingGrading.integral_eq_lem_300] at h₂
    nlinarith [convex_measure_eq_zero_lem_728 (FilteredRingGrading.propIndicator T)]
  have h₃ := (FilteredRingGrading.matrix_linear_le_lem_668 hm (FilteredRingGrading.propIndicator T)).trans h₁
  rw [← core_arithmetic_eq_lem_11358, FilteredRingGrading.abs_eq_lem_792]
  have h₄ : norm_integral_eq_of_measurable_lem (y.matrix_linear_eq_lem_3254 ⊞₂ (k : ℝ≥0) • (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254) ≤
      norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + norm_integral_eq_of_measurable_lem ((k : ℝ≥0) • (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254) := by
    simpa [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem] using CoreArithmeticNs3666.convex_measure_eq_lem_7224 y.matrix_linear_eq_lem_3254 ((k : ℝ≥0) • (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254) 0 0
  rw [convex_measure_eq_lem_6884, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith

private theorem core_arithmetic_le_lem_1566 {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) (k IsCombinatoricsGraphLePred60 ny : ℝ)
    (hk₁ : K.coreArithmeticDef_1504 4 ≤ k) (hk₂ : k ≤ 2 * K.coreArithmeticDef_1504 4) (hnx : IsCombinatoricsGraphLePred60 ≤ K.Q * K.lam) (hny : ny ≤ IsCombinatoricsGraphLePred60 + k) :
    K.coreArithmeticDef_1504 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.coreArithmeticDef_1504 60 + k / (K.Q : ℝ) ^ 15 + K.S.mvpoly_poly_eq_lem_4) + K.coreArithmeticDef_1504 40 +
      2 * K.coreArithmeticDef_1504 9 * K.lam + k ^ 2 / 2 + K.coreArithmeticDef_1504 10 * (2 * IsCombinatoricsGraphLePred60 + k) + 1 / (K.Q : ℝ) ^ 60 ≤
        k * K.coreArithmeticDef_1504 3 := by
  have val_fld_4140 := hK.tendsto_eventually_lem_46
  have core_arithmetic_exists_lem_758 : 0 ≤ k := (hK.convex_measure_lt_lem_126 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_1504 60 = K.coreArithmeticDef_1504 49 := hK.core_arithmetic_eq_lem_15244 rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_1504 19 = K.coreArithmeticDef_1504 8 := hK.core_arithmetic_eq_lem_15244 rfl
  have matrix_linear_eq_lem_9940 : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.coreArithmeticDef_1504 19 := by
    rw [div_le_iff₀ (hK.core_arithmetic_le_lem_4584 15)]
    have : (K.Q : ℝ) ^ 15 * K.coreArithmeticDef_1504 19 = K.coreArithmeticDef_1504 4 := hK.core_arithmetic_eq_lem_15244 rfl
    linarith
  have matrix_linear_eq_lem_662 : K.lam * K.S.mvpoly_poly_eq_lem_4 ≤ K.coreArithmeticDef_1504 60 :=
    calc K.lam * K.S.mvpoly_poly_eq_lem_4 ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 val_fld_4140.le
      _ = K.coreArithmeticDef_1504 60 := by rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]; ring
  have f1 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_662 (hK.core_arithmetic_le_lem_4584 11).le
  have linear_recurrence_eq_lem_228 : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.coreArithmeticDef_1504 19) = 2 * K.lam * K.coreArithmeticDef_1504 8 := by rw [← e2]; ring
  have linear_recurrence_eq_lem_836 : (K.Q : ℝ) ^ 11 * K.lam * (K.coreArithmeticDef_1504 60 + k / (K.Q : ℝ) ^ 15 + K.S.mvpoly_poly_eq_lem_4) =
      K.lam * ((K.Q : ℝ) ^ 11 * K.coreArithmeticDef_1504 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.mvpoly_poly_eq_lem_4) := by ring
  have artin_galois_ne_zero_lem_828 := (hK.convex_measure_lt_lem_126 10).le
  have a1 := mul_le_mul_of_nonneg_left hny artin_galois_ne_zero_lem_828
  have a2 := mul_le_mul_of_nonneg_left hnx artin_galois_ne_zero_lem_828
  have h_le_hyp_12198 : (K.Q : ℝ) * K.coreArithmeticDef_1504 10 = K.coreArithmeticDef_1504 9 := hK.core_arithmetic_eq_lem_21514 9
  have a3 : K.coreArithmeticDef_1504 10 * (K.Q * K.lam) = K.coreArithmeticDef_1504 9 * K.lam := by rw [← h_le_hyp_12198]; ring
  have polynomial_rings_le_lem_1128 := mul_le_mul_of_nonneg_left hk₂ core_arithmetic_exists_lem_758
  have mvpoly_poly_eq_lem_1986 : 1 / (K.Q : ℝ) ^ 60 ≤ K.coreArithmeticDef_1504 60 := by
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]; gcongr; exact hK.convex_measure_eventually_lem_86
  have c1 := mul_le_mul_of_nonneg_left (hK.core_arithmetic_le_lem_574 (show 3 < 4 by norm_num)) core_arithmetic_exists_lem_758
  have c2 := mul_le_mul_of_nonneg_left (hK.core_arithmetic_le_lem_574 (show 3 < 10 by norm_num)) core_arithmetic_exists_lem_758
  have matrix_linear_eq_lem_12938 := mul_le_mul_of_nonneg_left (hK.core_arithmetic_le_lem_574 (show 8 < 9 by norm_num)) val_fld_4140.le
  have combinatoricsGraphDef_634 := mul_le_mul_of_nonneg_left (hK.core_arithmetic_le_lem_574 (show 7 < 8 by norm_num)) val_fld_4140.le
  have combinatoricsGraphDef_290 := mul_le_mul_of_nonneg_left (hK.core_arithmetic_le_lem_574 (show 7 < 49 by norm_num)) val_fld_4140.le
  have polynomial_rings_prop_lem_1164 := hK.core_arithmetic_le_lem_574 (show 7 < 40 by norm_num)
  have matrix_linear_prop_lem_1382 := hK.core_arithmetic_le_lem_574 (show 7 < 49 by norm_num)
  have matrix_linear_prop_lem_1058 := hK.core_arithmetic_le_lem_574 (show 7 < 60 by norm_num)
  have matrix_linear_eq_lem_12148 : K.coreArithmeticDef_1504 7 ≤ K.lam * K.coreArithmeticDef_1504 7 := le_mul_of_one_le_left (hK.convex_measure_lt_lem_126 7).le hK.convex_measure_eventually_lem_86
  have p1 : K.coreArithmeticDef_1504 4 * K.coreArithmeticDef_1504 3 = K.coreArithmeticDef_1504 7 * K.lam := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_2972 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.convex_measure_lt_lem_126 3).le
  have matrix_linear_le_lem_1420 : 0 ≤ K.lam * K.coreArithmeticDef_1504 7 := mul_nonneg val_fld_4140.le (hK.convex_measure_lt_lem_126 7).le
  rw [linear_recurrence_eq_lem_836, e1]
  linarith

theorem core_arithmetic_eq_lem_8828 : IsCoreArithmeticEqPred1038 := by
  intro h_mem_hyp_4330 hMk h_mem_hyp_4110 h_step_hyp_20798 h_step_hyp_6948 A n ι _ _ K dep τ a hK hS V ω p x hω hp h_step_hyp_2592 hx log_height_finrank_log_le_lem_8
  have hM := hMk K hK
  have hR := h_mem_hyp_4110 K hK a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep))
  have val_fld_5846 := h_mem_hyp_4330 K.S a.F
  obtain ⟨-, hrp, -, hnx, h_coeff_ne_zero_hyp_14⟩ := V.rep 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))
  generalize V.x 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) = y at hrp hnx h_coeff_ne_zero_hyp_14 hfin ⊢
  obtain ⟨h_eq_hyp_5880, h_deg_eq_hyp_8, h_step_hyp_7328⟩ := h_step_hyp_20798 a hK hS V x hx log_height_finrank_log_le_lem_8
  generalize x.eval V.val = T at h_eq_hyp_5880 h_deg_eq_hyp_8 h_step_hyp_7328 ⊢
  obtain ⟨hk₁, hk₂, hk₀, h_step_hyp_39216⟩ := hK.core_arithmetic_le_lem_2290
  generalize ⌈K.coreArithmeticDef_1504 4⌉₊ = k at hk₁ hk₂ hk₀ h_step_hyp_39216
  have h_le_hyp_9270 : 1 ≤ K.Q ^ 10 := hK.core_arithmetic_le_lem_702 10
  have h_step_hyp_18200 : K.ConvexMeasureNs408 1 y := hrp.1
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : K.S.AbelianHeightsNs112 y := hM.prop_fld_2192 _ (hM.mid 1 y h_step_hyp_18200 h_le_hyp_9270)
  have hind := hM.ind k T y h_eq_hyp_5880 h_deg_eq_hyp_8 h_step_hyp_39216 h_step_hyp_18200
  have h_step_hyp_61164 : K.S.AbelianHeightsNs112 ((k : ℝ≥0) • FilteredRingGrading.propIndicator T) := hM.prop_fld_2192 _ hind.1
  have h_step_hyp_37496 : K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (G.wt dep 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) y (K.coreArithmeticDef_1504 50) 10
      (K.Q ^ 10) :=
    hR.mono _ y _ _ _ _ _ _ hrp (hK.convex_measure_le_lem_3740 (by norm_num : 50 ≤ 60)) (by norm_num) h_le_hyp_9270
  obtain ⟨hdist, hb⟩ := h_step_hyp_2592 y h_step_hyp_37496
  have hπ : 0 ≤ K.π := hK.normDef_24.1.le
  have hμ := hK.core_arithmetic_le_lem_5734
  have h_eq_hyp_676 := val_fld_5846.mono y _ _ _ (K.coreArithmeticDef_1504 60) (10 * K.π) K.μ (hR.core_arithmetic_prop_lem_586 _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have h_eq_hyp_6476 := val_fld_5846.mono _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (h_step_hyp_7328 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.coreArithmeticDef_1400 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.witt_subspace_le_of_submodule_lem_4 (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.convex_measure_le_lem_26 9) hμ
    have h₃ := mul_le_mul_of_nonneg_right (hK.convex_measure_le_lem_26 20) hK.coreArithmeticDef_1400.1
    linarith [hK.coreArithmeticDef_1400.2.1]
  have h_coeff_eq_hyp_48 := val_fld_5846.mono _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (val_fld_5846.box y _ _ _ _ _ _ h_eq_hyp_676 h_eq_hyp_6476 polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_61164) le_rfl le_rfl hm
  have he0 : 0 ≤ K.coreArithmeticDef_1504 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.mvpoly_poly_eq_lem_4 :=
    add_nonneg (add_nonneg (hK.convex_measure_lt_lem_126 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 h_coeff_eq_hyp_48
  have h_le_hyp_14672 : k ≤ K.S.CombinatoricsGraphNs470 :=
    h_step_hyp_39216.trans ((Nat.le_mul_of_pos_left _ (hK.core_arithmetic_le_lem_702 200)).trans hK.low.1)
  have combinatoricsGraphDef_132 := h_step_hyp_6948 K.S.c₀ K.J (K.coreArithmeticDef_1504 10) _ _ a.q a.Λ p y T K.S.CombinatoricsGraphNs470 k K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist K.S.one_le h_le_hyp_14672 hfin
    polynomial_rings_le_of_mvpoly_poly_lem_152.2.1 h_eq_hyp_5880 a.convex_measure_eq_lem_7024 hp hK.core_arithmetic_le_lem_4924.le (hK.convex_measure_lt_lem_126 10).le hdist (hb y) htop h_coeff_ne_zero_hyp_14
  have hC : K.S.c₀ * (K.S.CombinatoricsGraphNs470 : ℝ) * Real.log (2 * K.S.CombinatoricsGraphNs470) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.CombinatoricsGraphNs470 := by exact_mod_cast K.S.one_le
    have diff_on_diff_exists_lem_8 : Real.log (2 * K.S.CombinatoricsGraphNs470) ≤ 2 * K.S.CombinatoricsGraphNs470 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.CombinatoricsGraphNs470 : ℝ) * Real.log (2 * K.S.CombinatoricsGraphNs470) ≤ K.S.c₀ * K.S.CombinatoricsGraphNs470 * (2 * K.S.CombinatoricsGraphNs470) :=
          mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (mul_nonneg K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.CombinatoricsGraphNs470 : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.coreArithmeticDef_2634
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_1566 hK k _ _ hk₁ hk₂ hnx
    (core_arithmetic_le_lem_4688 y T k)) hK.core_arithmetic_le_lem_4924.le
  have h_lt_hyp_660 : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ h_lt_hyp_660
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
