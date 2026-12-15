module
public import Proofs.CoreArithmetic.CoreArithmeticNs504FinrankLogEq

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs504
open NumberField Module TopologicalSpace Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs

theorem core_arithmetic_prop_of_log_supp_lem (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (N N'' : ℕ+) (h_step_hyp_62784 abelianHeightsDef_64 artinGaloisDef_710 coreArithmeticDef_1330 discrLogAbsDef_6 mvpolyPolyDerivDef_68 : Place F → ℝ)
    (T : Finset (Place F)) (m g : ℕ) (ε E₀ : ℝ) (hm : 0 < m) (hε : 1 / ((g : ℝ) + 1) ≤ ε)
    (hfK : artinGaloisDef_710.support.Finite) (hfA : coreArithmeticDef_1330.support.Finite) (hK : ∀ w, |h_step_hyp_62784 w - artinGaloisDef_710 w| ≤ Real.log (w.bound N))
    (hA : ∀ w, |abelianHeightsDef_64 w - coreArithmeticDef_1330 w| ≤ Real.log (w.bound N)) (hD : ∀ w ∈ T, discrLogAbsDef_6 w ≤ mvpolyPolyDerivDef_68 w + Real.log (w.bound N))
    (hB : (∑ᶠ w, artinGaloisDef_710 w) + ∑ w ∈ T, (mvpolyPolyDerivDef_68 w - w.logNorm) ≤ 1 / ((g : ℝ) + 1) * ∑ᶠ w, coreArithmeticDef_1330 w + E₀)
    (h_le_hyp_4390 : -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w, coreArithmeticDef_1330 w) :
    (∑ᶠ w, h_step_hyp_62784 w) + ∑ w ∈ T, (discrLogAbsDef_6 w - w.logNorm) ≤
      E₀ + ε * ∑ᶠ w, abelianHeightsDef_64 w + 2 * finrank ℚ F * ((2 + ε) * Real.log (N : ℕ) + ε * Real.log (N'' : ℕ)) := by
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := Real.log (N : ℕ) with h_log_abs_hyp_20
  set L'' : ℝ := Real.log (N'' : ℕ) with h_step_hyp_36660
  set S : ℝ := ∑ᶠ w, coreArithmeticDef_1330 w with hS
  have h_le_hyp_4022 : 0 ≤ L := Real.log_natCast_nonneg _
  have h_le_hyp_7434 : 0 ≤ L'' := Real.log_natCast_nonneg _
  have core_arithmetic_exists_lem_828 : 0 ≤ d := Nat.cast_nonneg _
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hKs := (finrank_log_supp_le_lem hL N h_step_hyp_62784 artinGaloisDef_710 hfK hK).2
  have hAs := (finrank_log_supp_le_lem hL N abelianHeightsDef_64 coreArithmeticDef_1330 hfA hA).2
  rw [abs_le] at hKs hAs
  have hT : ∑ w ∈ T, (discrLogAbsDef_6 w - w.logNorm) ≤ ∑ w ∈ T, (mvpolyPolyDerivDef_68 w - w.logNorm) + 2 * d * L := by
    have h1 : ∑ w ∈ T, (discrLogAbsDef_6 w - w.logNorm) ≤ ∑ w ∈ T, ((mvpolyPolyDerivDef_68 w - w.logNorm) + Real.log (w.bound N)) :=
      Finset.sum_le_sum fun w hw => by linarith [hD w hw]
    rw [Finset.sum_add_distrib] at h1
    linarith [finrank_log_sum_le_lem_2 hL N T]
  have h_mem_hyp_4102 : 1 / ((g : ℝ) + 1) * S ≤ ε * S + 2 * ε * d * L'' := by
    rcases le_or_gt 0 S with h0 | h0
    · have : 0 ≤ 2 * ε * d * L'' := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hε h0]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h_le_hyp_5492 : (m : ℝ) * S ≤ S := by nlinarith
      have hneg : 1 / ((g : ℝ) + 1) * S < 0 := mul_neg_of_pos_of_neg (by positivity) h0
      have : -(2 * d * L'') ≤ S := le_trans h_le_hyp_4390 h_le_hyp_5492
      nlinarith [mul_le_mul_of_nonneg_left this hε0.le]
  have h_sum_le_hyp_16 : ε * S ≤ ε * ∑ᶠ w, abelianHeightsDef_64 w + 2 * ε * d * L := by
    nlinarith [mul_le_mul_of_nonneg_left (show S ≤ ∑ᶠ w, abelianHeightsDef_64 w + 2 * d * L by linarith) hε0.le]
  nlinarith

end Arithmetic2.CompleteVarieties.CoreArithmeticNs504
