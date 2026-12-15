import Proofs.WittSubspace.WittSubspaceFieldNsInfPlaceFin

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

theorem ideal_norm_ideal_ne_zero_of_fin_place_lem (v : FinitePlace F) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
  exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot

theorem ideal_norm_ideal_mem_of_fin_place_lem (T : Finset (FinitePlace F)) :
    Real.log (finPlaceIdealNormIdealDef_4 T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
  unfold finPlaceIdealNormIdealDef_4
  exact Real.log_prod fun v _ => ideal_norm_ideal_ne_zero_of_fin_place_lem v

theorem log_le_of_fin_place_lem_16 (T : Finset (FinitePlace F)) : 0 ≤ Real.log (finPlaceIdealNormIdealDef_4 T) := by
  rw [ideal_norm_ideal_mem_of_fin_place_lem]
  exact Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _

theorem ideal_norm_ideal_le_of_fin_place_sum_lem {N : ℕ} (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) -
        Real.log (finPlaceIdealNormIdealDef_4 T) ≤ finPlaceIdealNormIdealDef_10 T a := by
  rw [ideal_norm_ideal_mem_of_fin_place_lem, ← Finset.sum_sub_distrib]
  unfold finPlaceIdealNormIdealDef_10
  refine Finset.sum_le_sum fun v _ => ?_
  have hl := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hs : (∑ i, (a v i : ℝ)) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have h : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast h
  rw [← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right hs hl
  linarith

theorem discr_log_abs_le_lem_38 : IsWittSubspaceEqPred1140 := by
  intro IsArtinGaloisEqPred2136 h_le_hyp_1782 N q d t u hN F _ _ hd B hB T h_eq_hyp_2504 IsArtinGaloisExistsPred252 y hy c a J hc hw core_arithmetic_eq_lem_15176 hvol matrix_eq_zero_lem_168 ξ hξ h_eq_hyp_5628
  simp only [wittSubspaceDef_684, wittSubspaceDef_384] at matrix_eq_zero_lem_168
  push_cast at matrix_eq_zero_lem_168
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have hT := log_le_of_fin_place_lem_16 T
  have hB1 : 0 ≤ Real.log (matrixMatrixDef_218 B) := Real.log_nonneg (le_max_left _ _)
  have h_le_hyp_2020 : 0 ≤ discrLogAbsDef_4 T B := by unfold discrLogAbsDef_4; linarith
  have infPlaceFinPlaceDiscrDef : finPlaceDiscrLogDef_2 B ≤ discrLogAbsDef_4 T B := by unfold finPlaceDiscrLogDef_2 discrLogAbsDef_4; linarith
  have h_eq_hyp_1070 : Real.log (finPlaceIdealNormIdealDef_4 T) ≤ discrLogAbsDef_4 T B := by unfold discrLogAbsDef_4; linarith
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) ≤ (IsArtinGaloisEqPred2136 N q d (2 * t + 1) u : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h1 := mul_nonneg hA h_le_hyp_2020
  have h2 := mul_le_mul_of_nonneg_left h_eq_hyp_1070 (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
  have h3 := mul_le_mul_of_nonneg_left infPlaceFinPlaceDiscrDef hA
  have h5 := mul_le_mul_of_nonneg_left h_eq_hyp_1070 (Nat.cast_nonneg (α := ℝ) (coreArithmeticDef_1408 N q (2 * t + 1)))
  have core_arithmetic_eq_lem_23628 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (coreArithmeticDef_1408 N q (2 * t + 1))) h_le_hyp_2020
  have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1)) h_le_hyp_2020
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have h_le_hyp_3272 : J ≤ (d : ℝ) * J := le_mul_of_one_le_left h_lt_hyp_1466 core_arithmetic_eq_lem_3242
  have val_fld_6406 : Real.log (finPlaceIdealNormIdealDef_4 T) ≤ (d : ℝ) * J / (2 * ((t : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine h_le_hyp_1782 N q d (2 * t + 1) u hN F hd B hB T h_eq_hyp_2504 IsArtinGaloisExistsPred252 y hy c a J hc hw core_arithmetic_eq_lem_15176 ?_ (by linarith)
      (by linarith) ξ hξ h_eq_hyp_5628
  · have hden : ((2 * t + 1 : ℕ) : ℝ) + 1 = 2 * ((t : ℝ) + 1) := by push_cast; ring
    rw [hden]
    have hX : (d : ℝ) * J / ((t : ℝ) + 1) = 2 * ((d : ℝ) * J / (2 * ((t : ℝ) + 1))) := by
      rw [show (2 : ℝ) * ((t : ℝ) + 1) = ((t : ℝ) + 1) * 2 by ring, ← div_div]
      ring
    rw [hX] at hvol
    have hex := ideal_norm_ideal_le_of_fin_place_sum_lem T a
    linarith

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
