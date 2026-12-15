import Proofs.ConvexMeasure.MatrixLinearNs110WittSubspaceEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2)

private lemma fin_place_log_sum_exists_lem_2 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) {g h : X → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    U.mass_2 g ≤ U.mass_2 h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

private lemma integral_le_of_measurable_lem_8 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) {s : Set (Space2 n)}
    (hs : MeasurableSet s) (σ : Space2 n → X) (hσ : ∀ ξ ∈ s, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (g : X → ℝ≥0∞) :
    ∫⁻ ξ in s, g (σ ξ) ≤ U.mass_2 g :=
  calc ∫⁻ ξ in s, g (σ ξ) ≤ ∫⁻ ξ in s, ∑' x : U.abs_le_lem_6 ξ, g x :=
        setLIntegral_mono' hs fun ξ hξ =>
          ENNReal.le_tsum (f := fun x : U.abs_le_lem_6 ξ => g x) ⟨σ ξ, (hσ ξ hξ).1, (hσ ξ hξ).2⟩
    _ ≤ U.mass_2 g := setLIntegral_le_lintegral _ _

private lemma log_exp_norm_ne_zero_lem (a : ℂ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma exp_norm_le_of_log_lem_2 {l : ℂ} {φ K : ℝ} (hl : l ≠ 0) (h : |φ - Real.log (‖l‖ ^ 2)| ≤ K) :
    (‖l‖ ^ 2)⁻¹ ≤ Real.exp K * Real.exp (-φ) ∧ ‖l‖ ^ 2 ≤ Real.exp K * Real.exp φ := by
  have hpos : 0 < ‖l‖ ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [← Real.exp_add, ← Real.exp_add]
  constructor
  · rw [← Real.exp_log hpos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith)

theorem convex_measure_eq_lem_3574 : IsConvexMeasureEqPred202 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 mean n X _ U T φ hU hT hφ hl
  obtain ⟨l, h_diff_hyp_84, K, hK⟩ := hl
  refine ⟨Real.exp (2 * K), (Real.exp_pos _).le, ?_⟩
  intro X' _ π e f M h_step_hyp_11688 ρ τ hπ hf hM hρ h_norm_hyp_150 matrix_linear_eq_of_mvpoly_poly_lem_444 hτ h_step_hyp_20918
  obtain ⟨h_step_hyp_7510, -, hι⟩ := hT
  have hVs : T.V.IsMvpolyPolyAbsNeZeroPred2 := h_step_hyp_7510.1
  have h_step_hyp_9698 : T.V.ComplexAnalyticNs154 T.J := h_step_hyp_7510.2.2.2.2.1.1
  have h_ideal_ne_zero_hyp : ∀ x ∈ T.V.Ω, T.J x ≠ 0 := h_step_hyp_7510.2.2.2.2.2.1
  have hVU : T.V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_step_hyp_61992, -⟩ := h_step_hyp_7510.2.2.1
    intro x hx
    rw [h_step_hyp_61992] at hx
    exact hx.1
  obtain ⟨-, h_cont_hyp_40, -, h_sum_hyp_258, -⟩ := (witt_subspace_eq_of_mvpoly_poly_lem_350.change n X U T.V T.J hU h_step_hyp_7510).2.2.2 X' π e hπ
  set S := {ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0}
  have hS : S = witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ∩ T.matrix_linear_prop_of_mvpoly_poly_lem_2 := by
    ext ζ
    exact ⟨fun h => ⟨h.1, matrix_linear_eq_of_mvpoly_poly_lem_444 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have h_step_hyp_57186 : MeasurableSet S := hS ▸ hτ.1.measurableSet
  set F : Space2 n → ℂ := fun ζ => f (τ ζ) / (T.J (T.ι ζ) * l ζ) with h_step_hyp_33128
  have hden : ∀ ζ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2, T.J (T.ι ζ) * l ζ ≠ 0 := fun ζ hζ =>
    mul_ne_zero (h_ideal_ne_zero_hyp _ (hι.2.2 ζ hζ).1) (hK ζ hζ).1
  have h_diff_hyp_104 : DifferentiableOn ℂ F S := by
    rw [hS]
    have hfτ : DifferentiableOn ℂ (f ∘ τ) (witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ∩ T.matrix_linear_prop_of_mvpoly_poly_lem_2) := h_cont_hyp_40 f hf _ _ hτ
    have h_step_hyp_13016 : DifferentiableOn ℂ (T.J ∘ T.ι) T.matrix_linear_prop_of_mvpoly_poly_lem_2 := h_step_hyp_9698 _ _ hι
    refine (hfτ.mul (((h_step_hyp_13016.mono inter_subset_right).mul (h_diff_hyp_84.mono inter_subset_right)).inv
      fun ζ hζ => hden ζ hζ.2)).congr fun ζ _ => ?_
    simp [h_step_hyp_33128, div_eq_mul_inv]
  have h_eq_hyp_4502 := mean n h_step_hyp_11688 ρ T.V.Δ F hρ h_norm_hyp_150.2 h_diff_hyp_104
  set g : X' → ℝ≥0∞ := fun z => ENNReal.ofReal (‖f z / T.J (π z)‖ ^ 2 * Real.exp (-φ (π z))) with h_step_hyp_50890
  have h_ideal_hyp_106 : ∀ z ∈ π ⁻¹' T.V.Ω, ContinuousAt π z := fun z hz => hπ.1.continuousAt (hVU hz)
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) :=
    (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X' (U.pull π) (witt_subspace_eq_of_mvpoly_poly_lem_350.cover n X X' U π e hU.1 hπ).1).2.2.2.2.2.1 f hf
  have h_mem_hyp_1720 : ContinuousOn T.J T.V.Ω := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X T.V hVs).2.2.2.2.2.1 T.J h_step_hyp_9698
  have h_cont_hyp_74 : ContinuousOn (fun z => T.J (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (h_mem_hyp_1720 (π z) hz).comp (h_ideal_hyp_106 z hz).continuousWithinAt fun _ hw => hw
  have h_step_hyp_41532 : ContinuousOn (fun z => φ (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (hφ (π z) (hVU hz)).comp (h_ideal_hyp_106 z hz).continuousWithinAt fun _ hw => hVU hw
  have matrix_linear_mem_lem_2216 : ContinuousOn g (π ⁻¹' T.V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((((hfc.mono (preimage_mono hVU)).div h_cont_hyp_74 fun z hz => h_ideal_ne_zero_hyp _ hz).norm.pow 2).mul h_step_hyp_41532.neg.rexp)
  have hFg : ∀ ζ ∈ S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K) * g (τ ζ) := by
    intro ζ hζ
    have hζ' : ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ∩ T.matrix_linear_prop_of_mvpoly_poly_lem_2 := hS ▸ hζ
    have h_step_hyp_31366 := (hK ζ hζ'.2).1
    rw [log_exp_norm_ne_zero_lem, h_step_hyp_50890, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    simp only [h_step_hyp_33128, h_step_hyp_20918 ζ hζ']
    rw [← div_div, norm_div (f (τ ζ) / _), div_pow, div_eq_mul_inv]
    calc ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (‖l ζ‖ ^ 2)⁻¹
        ≤ ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (Real.exp K * Real.exp (-φ (T.ι ζ))) :=
          mul_le_mul_of_nonneg_left (exp_norm_le_of_log_lem_2 h_step_hyp_31366 (hK ζ hζ'.2).2).1 (by positivity)
      _ = Real.exp K * (‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * Real.exp (-φ (T.ι ζ))) := by ring
  have h_le_hyp_15442 : (T.V.pull π).mass_2 g ≤ M := by
    rw [h_sum_hyp_258 g matrix_linear_mem_lem_2216]
    refine le_trans (fin_place_log_sum_exists_lem_2 _ fun z => ?_) hM
    rw [log_exp_norm_ne_zero_lem, log_exp_norm_ne_zero_lem, h_step_hyp_50890, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    by_cases h_lt_hyp_1466 : T.J (π z) = 0
    · rw [h_lt_hyp_1466, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · rw [← mul_assoc, norm_div, div_pow, mul_div_cancel₀ _ (by positivity)]
  have hint : ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K * M) := by
    calc ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ∫⁻ ζ in S, ENNReal.ofReal (Real.exp K) * g (τ ζ) := setLIntegral_mono' h_step_hyp_57186 hFg
      _ = ENNReal.ofReal (Real.exp K) * ∫⁻ ζ in S, g (τ ζ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp K) * M := by
          gcongr
          exact (integral_le_of_measurable_lem_8 (T.V.pull π) h_step_hyp_57186 τ (hS ▸ hτ.2.2) g).trans h_le_hyp_15442
      _ = ENNReal.ofReal (Real.exp K * M) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]
  have hA : ‖F h_step_hyp_11688‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ Real.exp K * M :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h_eq_hyp_4502.trans hint)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := (exp_norm_le_of_log_lem_2 (hK h_step_hyp_11688 h_norm_hyp_150).1 (hK h_step_hyp_11688 h_norm_hyp_150).2).2
  have hfeq : ‖f (τ h_step_hyp_11688)‖ ^ 2 = ‖F h_step_hyp_11688‖ ^ 2 * (‖T.J (T.ι h_step_hyp_11688)‖ ^ 2 * ‖l h_step_hyp_11688‖ ^ 2) := by
    have : f (τ h_step_hyp_11688) = F h_step_hyp_11688 * (T.J (T.ι h_step_hyp_11688) * l h_step_hyp_11688) := (div_mul_cancel₀ _ (hden h_step_hyp_11688 h_norm_hyp_150)).symm
    rw [this, norm_mul, norm_mul, mul_pow, mul_pow]
  calc ‖f (τ h_step_hyp_11688)‖ ^ 2 * ∏ i, ρ i ^ 2 = (‖F h_step_hyp_11688‖ ^ 2 * ∏ i, ρ i ^ 2) * (‖T.J (T.ι h_step_hyp_11688)‖ ^ 2 * ‖l h_step_hyp_11688‖ ^ 2) := by
        rw [hfeq]; ring
    _ ≤ (Real.exp K * M) * (‖T.J (T.ι h_step_hyp_11688)‖ ^ 2 * (Real.exp K * Real.exp (φ (T.ι h_step_hyp_11688)))) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (2 * K) * M * Real.exp (φ (T.ι h_step_hyp_11688)) * ‖T.J (T.ι h_step_hyp_11688)‖ ^ 2 := by
        rw [show 2 * K = K + K by ring, Real.exp_add]; ring

end Arithmetic2.MilnorWood.MatrixLinearNs110
