import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs184DetCardLe
import Proofs.WittSubspace.AbelianHeightsNs16PolynomialRingsNs244

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

namespace X

lemma integrable_integral_eq_lem_2 {L : Type} [Field L] {r : ℕ} (v : AbsoluteValue L ℝ)
    (M : Matrix (Fin r) (Fin r) L) : defect v M = PolynomialRingsNs30 v M := rfl

lemma log_le_lem_592 (r : ℕ) : Real.log (r.factorial : ℝ) ≤ r * Real.log r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    simp
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos r)
      (by exact_mod_cast Nat.factorial_le_pow r)

lemma log_le_lem_194 {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) :
    2 * Real.log (matrixLinearDef_800 v r) ≤ 2 * AbelianHeightsNs16.IsLogPrimeEqPred v r := by
  by_cases core_arithmetic_eq_lem_15176 : IsNonarchimedean ⇑v
  · simp [matrixLinearDef_800, AbelianHeightsNs16.IsLogPrimeEqPred, core_arithmetic_eq_lem_15176]
  · have h1 : matrixLinearDef_800 v r = (r.factorial : ℝ) * (r : ℝ) ^ r := by simp [matrixLinearDef_800, core_arithmetic_eq_lem_15176]
    have h2 : AbelianHeightsNs16.IsLogPrimeEqPred v r = 2 * r * Real.log r := by simp [AbelianHeightsNs16.IsLogPrimeEqPred, core_arithmetic_eq_lem_15176]
    rw [h1, h2]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp
    · have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
      have hp : (0 : ℝ) < (r : ℝ) ^ r := pow_pos (by exact_mod_cast h) r
      rw [Real.log_mul hf.ne' hp.ne', Real.log_pow]
      have := log_le_lem_592 r
      linarith

theorem artin_galois_eq_lem_2254 : AbelianHeightsNs16.PolynomialRingsNs1846 := by
  intro L _ v r r' S hS
  obtain ⟨g, hg, diff_det_eq_of_matrix_lem_6, hle⟩ := MatrixLinearNs184.PolynomialRingsNs1846 v S (Fintype.linearIndependent_iff.mpr fun d hd => by
    have hSd : S.mulVec d = 0 := by
      funext l
      have h := congrFun hd l
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using h
    exact fun i => congrFun (hS d hSd) i)
  exact ⟨⟨g, hg⟩, diff_det_eq_of_matrix_lem_6, hle⟩

theorem polynomial_rings_eq_lem_2540 : AbelianHeightsNs16.PolynomialRingsNs1210 := by
  intro L _ v r r' M M' S T la la' a a' hM hM' hT val_fld_1746 h_step_hyp_39964 ha hla h_step_hyp_49148
  have h := log_prop_of_matrix_det_lem v M M' S T la la' a a' hM hM' hT val_fld_1746 h_step_hyp_39964 ha hla h_step_hyp_49148
  have hk := log_le_lem_194 v r
  rw [integrable_integral_eq_lem_2, integrable_integral_eq_lem_2]
  linarith

theorem core_arithmetic_eq_lem_4784 : AbelianHeightsNs16.PolynomialRingsNs1130 := by
  intro L _ _ r M hM
  obtain ⟨h1, h2⟩ := MatrixLinearNs184.PolynomialRingsNs1130 M hM
  have hl := log_le_lem_592 r
  have hn : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hl hn
  simp only [Fintype.card_fin] at h1 h2
  refine ⟨fun S => ?_, fun v => ?_⟩
  · have h := h1 S
    simp only [integrable_integral_eq_lem_2]
    linarith
  · have h := h2 v
    rw [integrable_integral_eq_lem_2]
    linarith

theorem core_arithmetic_eq_lem_14608 : AbelianHeightsNs16.PolynomialRingsNs1896 := by
  intro L ArtinGaloisNs1088 ι _ _ V V' g Z Z' h_exp_le_hyp_62 hg h_step_hyp_33202
  obtain ⟨z, z', c, hz, hz', hd, hd', H⟩ := MatrixLinearNs184.PolynomialRingsNs1896 V V' g Z Z' h_exp_le_hyp_62 hg h_step_hyp_33202
  refine ⟨z, z', c, hz, hz', hd, hd', fun v s t a a' hst ht ha hla h_step_hyp_49148 => ?_⟩
  have h := H v s t a a' hst ht ha hla h_step_hyp_49148
  have hk := log_le_lem_194 v (artinGaloisDef_56 V Z)
  rw [integrable_integral_eq_lem_2, integrable_integral_eq_lem_2]
  linarith

end X

end MatrixLinearNs184
