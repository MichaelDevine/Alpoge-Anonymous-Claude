module
public import Proofs.ConvexMeasure.CorollariesAbsEqZeroPart3

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma measurable_closed_norm_eq_lem : MeasurableSet (((↑) : ℍ → ℂ) '' ModularGroup.fd) := by
  refine measurableEmbedding_coe.measurableSet_image.mpr (IsClosed.measurableSet ?_)
  exact (isClosed_le continuous_const (Complex.continuous_normSq.comp continuous_coe)).inter
    (isClosed_le (continuous_abs.comp continuous_re) continuous_const)

private lemma norm_eq_lem_298 (c : ℕ) :
    ‖(c : ℂ) * (2 * π * Complex.I)‖ₑ ^ 2 = ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  simp [Complex.norm_real, abs_of_pos pi_pos]
  ring

theorem convex_measure_eq_of_measurable_ncard_lem (hE : ComplexAnalyticNs44) (hA : IsDiffOnDiffMeasurableEqZeroPred) {M : ℕ}
    (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} {c : ℕ} (hM : 1 ≤ M) (hc : 1 ≤ c) (ha : a 1 ≠ 0)
    (hf : CoreArithmeticNs2810 f a) (σ : SL(2, ℤ)) :
    AEMeasurable (fun w : ℂ => (((((↑) : ℍ → ℂ) '' ModularGroup.fd) ∩
        (fun z : ℂ => (c : ℂ) * abelianHeightsDef_800 a (σ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞)) ∧
    ∫⁻ w : ℂ, (((((↑) : ℍ → ℂ) '' ModularGroup.fd) ∩
        (fun z : ℂ => (c : ℂ) * abelianHeightsDef_800 a (σ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞) =
      ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) * normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) ModularGroup.fd := by
  set F : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] σ with hF
  set g : ℂ → ℂ := fun z => (c : ℂ) * abelianHeightsDef_800 a (σ • ofComplex z) with hg
  set U : Set ℂ := {z | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hsU : ((↑) : ℍ → ℂ) '' ModularGroup.fd ⊆ U := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  have diff_deriv_eq_lem_12 : ∀ z ∈ U, HasDerivAt g ((c : ℂ) * (2 * π * Complex.I * F (ofComplex z))) z := by
    intro z hz
    have h := (hE M f a hM hf).2.1 σ (ofComplex z)
    rw [ofComplex_apply_of_im_pos hz] at h ⊢
    exact h.const_mul (c : ℂ)
  have hdiff : DifferentiableOn ℂ g U := fun z hz => (diff_deriv_eq_lem_12 z hz).differentiableAt.differentiableWithinAt
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have polynomialRingsDef_1086 : {z ∈ U | deriv g z = 0}.Countable := by
    refine (abs_eq_zero_lem_352 f ha hf σ).mono ?_
    rintro z ⟨hz, h_step_hyp_21172⟩
    refine ⟨hz, ?_⟩
    rw [(diff_deriv_eq_lem_12 z hz).deriv] at h_step_hyp_21172
    simpa [hc0, pi_ne_zero, Complex.I_ne_zero] using h_step_hyp_21172
  obtain ⟨h1, h2⟩ := hA g U _ hUo hdiff hsU measurable_closed_norm_eq_lem polynomialRingsDef_1086
  refine ⟨h1, h2.trans ?_⟩
  have matrix_linear_exists_lem_288 : ∀ z ∈ ((↑) : ℍ → ℂ) '' ModularGroup.fd, ‖deriv g z‖ₑ ^ 2 =
      ‖(c : ℂ) * (2 * π * Complex.I)‖ₑ ^ 2 * ‖F (ofComplex z)‖ₑ ^ 2 := by
    intro z hz
    rw [(diff_deriv_eq_lem_12 z (hsU hz)).deriv, ← mul_pow, ← enorm_mul]
    congr 2
    ring
  rw [setLIntegral_congr_fun measurable_closed_norm_eq_lem matrix_linear_exists_lem_288,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top), norm_eq_lem_298]
  rfl

end Corollaries
