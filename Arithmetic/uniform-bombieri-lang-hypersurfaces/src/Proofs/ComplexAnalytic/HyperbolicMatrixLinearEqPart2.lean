import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs818ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs2006FinrankIntegralLe
import Proofs.ConvexMeasure.ConvexMeasureNs546ConvexMeasureEq
import Proofs.ComplexAnalytic.ComplexAnalyticNs130DerivSuppNorm
import Proofs.ConvexMeasure.ConvexMeasureNs1704CoreArithmeticEqPart2

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic

variable {n : ℕ}

private lemma matrix_linear_eq_lem_3230 (hL : IsMatrixExistsPred148) {f : Space2 n → ℝ} {z : Space2 n} (m : ℝ)
    (hf : ContDiffAt ℝ 2 f z) (u : Space2 n) : derivDef_60 (fun x => m * f x) z u = m * derivDef_60 f z u := by
  have h := hL.2.2.1 (Space2 n) (fun t => m * t) f z u hf (by fun_prop)
  have h1 : deriv (fun t : ℝ => m * t) = fun _ => m := by
    funext t; simp
  rw [h1] at h
  rw [show (fun x => m * f x) = (fun t => m * t) ∘ f from rfl, h]
  simp

private lemma complex_analytic_eq_lem_656 {Ω Ω' : Set (Space2 n)} {w : Space2 n → ℝ} {m : ℝ} (hw : IsConvexMeasureLePred104 Ω w)
    (h_step_hyp_61992 : Ω' ⊆ Ω) (hm : 0 ≤ m) : IsConvexMeasureLePred104 Ω' (fun z => m * w z) := by
  obtain ⟨⟨h_step_hyp_21888, hlb⟩, h_eq_hyp_8354⟩ := hw
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, fun y v core_arithmetic_eq_lem_15176 => ?_⟩
  · exact (continuous_const_mul m).continuousAt.comp_upperSemicontinuousWithinAt
      ((h_step_hyp_21888 x (h_step_hyp_61992 hx)).mono h_step_hyp_61992) (fun a b hab => mul_le_mul_of_nonneg_left hab hm)
  · obtain ⟨b, hb⟩ := hlb y (h_step_hyp_61992 hy)
    exact ⟨m * b, hb.mono fun z hz => mul_le_mul_of_nonneg_left hz hm⟩
  · have h := h_eq_hyp_8354 y v (fun ζ hζ => h_step_hyp_61992 (core_arithmetic_eq_lem_15176 ζ hζ))
    have h2 : Real.circleAverage (fun ζ => m * w (y + ζ • v)) 0 1 =
        m * Real.circleAverage (fun ζ => w (y + ζ • v)) 0 1 :=
      Real.circleAverage_smul (a := m) (f := fun ζ => w (y + ζ • v))
    rw [h2]
    exact mul_le_mul_of_nonneg_left h hm

private lemma integral_le_lem_6 {N : ℕ} {f : Space2 n → ENNReal} {B : Set (Space2 n)}
    {p : Fin N → Space2 n} {t : ℝ} {M : ENNReal} (hp : B ⊆ ⋃ j, ball (p j) t)
    (hloc : ∀ j, (B ∩ ball (p j) t).Nonempty → ∫⁻ z in B ∩ ball (p j) t, f z ≤ M) :
    ∫⁻ z in B, f z ≤ N * M := by
  calc ∫⁻ z in B, f z ≤ ∫⁻ z in ⋃ j, B ∩ ball (p j) t, f z := lintegral_mono_set fun z hz => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hp hz)
          exact mem_iUnion.2 ⟨j, hz, hj⟩
    _ ≤ ∑' j, ∫⁻ z in B ∩ ball (p j) t, f z := lintegral_iUnion_le _ _
    _ = ∑ j, ∫⁻ z in B ∩ ball (p j) t, f z := tsum_fintype _
    _ ≤ ∑ _j : Fin N, M := Finset.sum_le_sum fun j _ => by
          by_cases coeff_ne_zero_of_val_lem : (B ∩ ball (p j) t).Nonempty
          · exact hloc j coeff_ne_zero_of_val_lem
          · rw [not_nonempty_iff_eq_empty.1 coeff_ne_zero_of_val_lem, Measure.restrict_empty, lintegral_zero_measure]
            exact zero_le
    _ = N * M := by simp

private lemma complex_analytic_prop_of_diff_on_diff_lem_4 (hH : ConvexMeasureNs814) {χ : Space2 n → ℝ} {δ K : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ z ∈ ball 0 δ, χ z = 1) (hsupp : tsupport χ ⊆ closedBall 0 (1 / 2))
    (hK : ∀ z, ‖fderiv ℝ χ z‖ ≤ K) {U : Set (Space2 n)} {y : Space2 n} {H : Space2 n → ℂ}
    {W V : Space2 n → ℝ} {s R C : ℝ} (hs : 0 < s) (hR : 4 ≤ R) (h_le_hyp_14022 : 1 ≤ δ * R) (hC : 0 ≤ C)
    (hU : closedBall y (R * s / 2) ⊆ U) (h_step_hyp_52890 : DifferentiableOn ℂ H (ball y (R * s)))
    (h_step_hyp_30206 : ENNReal.ofReal (s ^ (2 * n)) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-V z)))
    (h_mem_hyp_3654 : ∀ z ∈ ball y ((R - 1) * s), δ * R * s ≤ ‖z - y‖ → ‖H z‖ ^ 2 * Real.exp (-V z) ≤ C)
    (hWV : ∀ z ∈ ball y (R * s), W z ≤ V z) :
    ∃ g : Space2 n → ℂ, IsSuppSubsetPred4 U g ∧ tsupport g ⊆ closedBall y (R * s / 2) ∧
      mass_2 U (fun z => matrixNormSumDef fun j => derivDef_32 g z (convexMeasureDef_898 j)) W ≤
        ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2) *
          ∫⁻ z in ball y (R * s), ENNReal.ofReal (Real.exp (V z - W z)) ∧
      ENNReal.ofReal (s ^ (2 * n)) ≤ mass_2 U (fun z => ‖g z‖ ^ 2) W := by
  have h_lt_hyp_906 : 0 < R * s := by positivity
  have h_analytic_hyp_18 : AnalyticOnNhd ℂ H (ball y (R * s)) := ((hH n _ isOpen_ball).1 H h_step_hyp_52890).1
  obtain ⟨matrix_linear_mem_lem_2216, h_step_hyp_14930, h_step_hyp_28628, h_norm_hyp_92, hgd⟩ := ComplexAnalyticNs130.supp_subset_of_analytic_deriv_lem hχ h1 hsupp hK h_lt_hyp_906 h_analytic_hyp_18
  refine ⟨fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z, ⟨matrix_linear_mem_lem_2216, h_step_hyp_14930, h_step_hyp_28628.trans hU⟩, h_step_hyp_28628, ?_, ?_⟩
  · have h_ne_zero_hyp_604 : 0 ≤ n * K ^ 2 * C / (R * s) ^ 2 := by positivity
    have matrix_linear_exists_lem_288 : ∀ z, ENNReal.ofReal ((matrixNormSumDef fun j => derivDef_32 (fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z) z
        (convexMeasureDef_898 j)) * Real.exp (-W z)) ≤ (ball y (R * s)).indicator
          (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z := by
      intro z
      have hnb := hgd z
      split_ifs at hnb with h_submodule_eq_hyp_12
      · have hzb : z ∈ ball y (R * s) := by
          rw [mem_ball, dist_eq_norm]; linarith [h_submodule_eq_hyp_12.2]
        rw [indicator_of_mem hzb]
        apply ENNReal.ofReal_le_ofReal
        have h_mem_hyp_976 : z ∈ ball y ((R - 1) * s) := by
          rw [mem_ball, dist_eq_norm]
          linarith [h_submodule_eq_hyp_12.2, mul_pos (by linarith : (0 : ℝ) < R / 2 - 1) hs]
        have h_le_hyp_1782 := h_mem_hyp_3654 z h_mem_hyp_976 (by rw [mul_assoc]; exact h_submodule_eq_hyp_12.1)
        have hsplit : Real.exp (-W z) = Real.exp (-V z) * Real.exp (V z - W z) := by
          rw [← Real.exp_add]; ring_nf
        calc (matrixNormSumDef fun j => derivDef_32 (fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z) z (convexMeasureDef_898 j)) *
              Real.exp (-W z) ≤ (n * K ^ 2 / (R * s) ^ 2 * ‖H z‖ ^ 2) * Real.exp (-W z) :=
              mul_le_mul_of_nonneg_right hnb (Real.exp_pos _).le
          _ = n * K ^ 2 / (R * s) ^ 2 * (‖H z‖ ^ 2 * Real.exp (-V z)) * Real.exp (V z - W z) := by
              rw [hsplit]; ring
          _ ≤ n * K ^ 2 / (R * s) ^ 2 * C * Real.exp (V z - W z) := by gcongr
          _ = n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z) := by ring
      · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hnb (Real.exp_pos _).le)]
        exact zero_le
    simp only [mass_2]
    calc _ ≤ ∫⁻ z in U, (ball y (R * s)).indicator
            (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z :=
          lintegral_mono fun z => matrix_linear_exists_lem_288 z
      _ ≤ ∫⁻ z, (ball y (R * s)).indicator
            (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ z in ball y (R * s), ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z)) :=
          lintegral_indicator measurableSet_ball _
      _ = _ := by
          simp_rw [ENNReal.ofReal_mul h_ne_zero_hyp_604]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · simp only [mass_2]
    have hsub : ball y s ⊆ U := fun x hx => hU (ball_subset_closedBall
      (ball_subset_ball (by linarith [mul_pos (by linarith : (0 : ℝ) < R / 2 - 1) hs]) hx))
    refine h_step_hyp_30206.trans ((setLIntegral_mono' measurableSet_ball fun z hz => ?_).trans
      (lintegral_mono_set hsub))
    apply ENNReal.ofReal_le_ofReal
    have hzs : dist z y < s := hz
    have matrix_linear_eq_lem_13028 : z ∈ ball y (δ * (R * s)) := by
      rw [mem_ball]
      calc dist z y < s := hzs
        _ ≤ δ * R * s := le_mul_of_one_le_left hs.le h_le_hyp_14022
        _ = δ * (R * s) := by ring
    have h_mem_hyp_2100 : z ∈ ball y (R * s) := by
      rw [mem_ball]; linarith [mul_pos (by linarith : (0 : ℝ) < R - 1) hs]
    rw [h_norm_hyp_92 z matrix_linear_eq_lem_13028]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hWV z h_mem_hyp_2100))) (sq_nonneg _)

private lemma complex_analytic_lt_lem_4 {CoreArithmeticNs966 Q N C₂ τ R σ s m : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hms : m * s ^ 2 = σ ^ 2) (h_eq_hyp_322 : CoreArithmeticNs966 * Q * N * 4 ^ n * C₂ < τ * R ^ 2 * σ ^ 2) :
    CoreArithmeticNs966 * (Q / (R * s) ^ 2 * (N * ((2 * s) ^ (2 * n) * C₂))) < τ * m * s ^ (2 * n) := by
  have e1 : CoreArithmeticNs966 * (Q / (R * s) ^ 2 * (N * ((2 * s) ^ (2 * n) * C₂))) =
      (CoreArithmeticNs966 * Q * N * 4 ^ n * C₂) * (s ^ (2 * n) / (R ^ 2 * s ^ 2)) := by
    rw [mul_pow 2 s, pow_mul (2 : ℝ) 2 n]
    field_simp
    ring
  have e2 : τ * m * s ^ (2 * n) = (τ * R ^ 2 * σ ^ 2) * (s ^ (2 * n) / (R ^ 2 * s ^ 2)) := by
    rw [← hms]
    field_simp
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right h_eq_hyp_322 (by positivity)

private lemma exp_le_lem_170 (hn : 0 < n) {Y β σ c' D δ : ℝ} (hY : 0 ≤ Y) (hβ : 0 < β) (hσ : 0 < σ)
    (hc' : 0 < c') (hD : 1 ≤ D) (hδ : 0 < δ) :
    ∃ R τ : ℝ, 4 ≤ R ∧ 1 ≤ δ * R ∧ 0 < τ ∧ τ ≤ 1 ∧ τ * (R * σ) ^ 2 ≤ 4 ∧
      D * τ * (R * σ) ^ (2 * n) ≤ c' ∧
      Y * (2 * (2 * R) + 3) ^ (2 * n) * Real.exp (-β * R ^ 2) < τ * R ^ 2 * σ ^ 2 := by
  obtain ⟨E, h_step_hyp_46612⟩ : ∃ E : ℝ, E = min 1 (min (4 / σ ^ 2) (c' / (D * σ ^ (2 * n)))) := ⟨_, rfl⟩
  have h_step_hyp_4904 : 0 < E := by
    rw [h_step_hyp_46612]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A : ℝ, A = Y * 5 ^ (2 * n) := ⟨_, rfl⟩
  obtain ⟨R, hRA, h_le_hyp_10906⟩ : ∃ R : ℝ, A * R ^ (4 * n) * Real.exp (-β * R ^ 2) < E * σ ^ 2 ∧
      max 4 (1 / δ) ≤ R := by
    have hlim : Tendsto (fun R : ℝ => A * R ^ (4 * n) * Real.exp (-β * R ^ 2)) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * n : ℕ) : ℝ) β hβ
      have h2 : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
      have h3 := (h1.comp h2).const_mul A
      rw [mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards with R
      show A * ((R ^ 2) ^ ((2 * n : ℕ) : ℝ) * Real.exp (-β * R ^ 2)) = _
      rw [Real.rpow_natCast]
      ring
    exact ((hlim.eventually (gt_mem_nhds (by positivity))).and (eventually_ge_atTop _)).exists
  have h_step_hyp_53540 : 4 ≤ R := (le_max_left _ _).trans h_le_hyp_10906
  have h_step_hyp_14068 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have h_le_hyp_14022 : 1 ≤ δ * R := by
    have h : 1 / δ ≤ R := (le_max_right _ _).trans h_le_hyp_10906
    rw [div_le_iff₀ hδ] at h
    linarith
  have h_lt_hyp_638 : 0 < R * σ := mul_pos h_step_hyp_14068 hσ
  refine ⟨R, min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))), h_step_hyp_53540, h_le_hyp_14022,
    lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _) :
      min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) ≤ 4 / (R * σ) ^ 2)
      (sq_nonneg (R * σ))
    rwa [div_mul_cancel₀ _ (by positivity)] at h
  · have h := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) :
      min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) ≤ c' / (D * (R * σ) ^ (2 * n)))
      (by positivity : (0 : ℝ) ≤ D * (R * σ) ^ (2 * n))
    rw [mul_div_cancel₀ _ (by positivity)] at h
    linarith
  · set τ := min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) with h_step_hyp_22742
    have h_le_hyp_4186 : 1 ≤ R ^ (2 * n) := one_le_pow₀ hR1
    have h_le_hyp_668 : R ^ 2 ≤ R ^ (2 * n) := pow_le_pow_right₀ hR1 (by omega)
    have h_le_hyp_5570 : E ≤ τ * R ^ (2 * n) := by
      rw [h_step_hyp_46612, h_step_hyp_22742, min_mul_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (by positivity)]
      refine min_le_min (by linarith) (min_le_min ?_ (le_of_eq ?_))
      · rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : 4 / σ ^ 2 * (R ^ 2 * σ ^ 2) = 4 * R ^ 2 := by field_simp
        rw [this]
        linarith
      · rw [mul_pow]
        field_simp
    have he0 := (Real.exp_pos (-β * R ^ 2)).le
    have val_fld_3076 : (2 * (2 * R) + 3) ^ (2 * n) ≤ 5 ^ (2 * n) * R ^ (2 * n) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h_step_hyp_39138 : Y * (2 * (2 * R) + 3) ^ (2 * n) * Real.exp (-β * R ^ 2) ≤
        A * R ^ (2 * n) * Real.exp (-β * R ^ 2) := by
      rw [h_step_hyp_60346]
      have := mul_le_mul_of_nonneg_left val_fld_3076 hY
      nlinarith
    have h4 : A * R ^ (2 * n) * Real.exp (-β * R ^ 2) * R ^ (2 * n) < τ * σ ^ 2 * R ^ (2 * n) := by
      have e : A * R ^ (2 * n) * Real.exp (-β * R ^ 2) * R ^ (2 * n) =
          A * R ^ (4 * n) * Real.exp (-β * R ^ 2) := by ring
      rw [e]
      calc A * R ^ (4 * n) * Real.exp (-β * R ^ 2) < E * σ ^ 2 := hRA
        _ ≤ τ * R ^ (2 * n) * σ ^ 2 := mul_le_mul_of_nonneg_right h_le_hyp_5570 (sq_nonneg σ)
        _ = τ * σ ^ 2 * R ^ (2 * n) := by ring
    have h5 := lt_of_mul_lt_mul_right h4 (by positivity)
    have h_le_hyp_8702 : 0 < τ := lt_min one_pos (lt_min (by positivity) (by positivity))
    have core_arithmetic_eq_lem_23628 : τ * σ ^ 2 ≤ τ * R ^ 2 * σ ^ 2 := by
      have : 1 ≤ R ^ 2 := one_le_pow₀ hR1
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ τ * σ ^ 2)
      nlinarith
    linarith

set_option maxHeartbeats 800000 in
theorem complex_analytic_eq_lem_378 : IsCoreArithmeticEqPred2086 := by
  intro hL hH hP h_step_hyp_57186 h_mem_hyp_3828 h_finrank_le_hyp_46 h_eq_hyp_2758 h_eq_hyp_6382 h_scheme_hyp_26 h_step_hyp_40508 n y₀ r b c w hn hr hc hw hb hd
  have h_step_hyp_57654 : IsConvexMeasureLePred104 (ball y₀ r) w := MatrixLinearNs818.matrix_linear_prop_lem_2486 hP isOpen_ball hw hc hd
  obtain ⟨⟨ρ, hρ⟩, h_step_hyp_52332⟩ := h_step_hyp_57186 n
  have h_eq_hyp_8000 := h_step_hyp_52332 (ball y₀ r) w ρ isOpen_ball h_step_hyp_57654 hρ
  obtain ⟨Λ₀, hG⟩ := h_eq_hyp_2758 n y₀ r b w ρ hr h_step_hyp_57654 hb hρ
  generalize h_step_hyp_17858 : {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100), integralDef_14 ρ s w y ≤ w y + Λ₀ * s ^ 2 ∧
    ∀ z ∈ ball y (10 * s), sumDef_464 (integralDef_14 ρ s w) z ≤ Λ₀} = G at hG
  have h_measurable_hyp_90 : ∀ a ∈ G, a ∈ ball y₀ (r / 2) ∧ ∀ s ∈ Ioo 0 (r / 100),
      integralDef_14 ρ s w a ≤ w a + Λ₀ * s ^ 2 ∧ ∀ z ∈ ball a (10 * s), sumDef_464 (integralDef_14 ρ s w) z ≤ Λ₀ := by
    intro a ha
    rw [← h_step_hyp_17858] at ha
    exact ha
  obtain ⟨Λ, h_step_hyp_40176⟩ : ∃ Λ : ℝ, Λ = max Λ₀ 1 := ⟨_, rfl⟩
  have h_le_hyp_7142 : 1 ≤ Λ := h_step_hyp_40176 ▸ le_max_right _ _
  have h_le_hyp_13046 : Λ₀ ≤ Λ := h_step_hyp_40176 ▸ le_max_left _ _
  have h_le_hyp_6862 : 0 < Λ := by linarith
  obtain ⟨l, h_step_hyp_316⟩ : ∃ l : ℝ, l = c / Λ ^ (n - 1) := ⟨_, rfl⟩
  have h_ne_zero_hyp_608 : 0 < l := by rw [h_step_hyp_316]; positivity
  have h_step_hyp_52744 : ∀ s > (0 : ℝ), ∀ z, closedBall z s ⊆ ball y₀ r → sumDef_464 (integralDef_14 ρ s w) z ≤ Λ →
      ContDiffAt ℝ ∞ (integralDef_14 ρ s w) z ∧ w z ≤ integralDef_14 ρ s w z ∧
      ∀ u, l * matrixNormSumDef u ≤ derivDef_60 (integralDef_14 ρ s w) z u ∧ derivDef_60 (integralDef_14 ρ s w) z u ≤ Λ * matrixNormSumDef u := by
    intro s hs z hz matrix_linear_mem_lem_1702
    obtain ⟨hcd, hle, -⟩ := h_eq_hyp_8000.2 s hs z hz
    have diff_det_eq_of_matrix_lem_6 := h_mem_hyp_3828 n (ball y₀ r) w ρ c isOpen_ball hw hd hρ s hs z hz
    obtain ⟨h1, h2⟩ := h_finrank_le_hyp_46 n _ z c hc (hcd.of_le (by simp)) diff_det_eq_of_matrix_lem_6
    refine ⟨hcd, hle, fun u => ⟨h_step_hyp_316 ▸ h2 Λ matrix_linear_mem_lem_1702 u, (h1 u).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right matrix_linear_mem_lem_1702 (Finset.sum_nonneg fun j _ => by positivity)
  obtain ⟨κ, hκ, C₂, hE⟩ := h_eq_hyp_6382 n
  obtain ⟨σ, h_step_hyp_62168⟩ : ∃ σ : ℝ, σ = min 1 (κ / (Λ * (1 + 64 * n))) := ⟨_, rfl⟩
  have h_le_hyp_11494 : 0 < σ := by rw [h_step_hyp_62168]; exact lt_min one_pos (by positivity)
  have hσ1 : σ ≤ 1 := h_step_hyp_62168 ▸ min_le_left _ _
  have h_step_hyp_46118 : Λ * σ ^ 2 * (1 + 64 * n) ≤ κ := by
    have h1 : σ ^ 2 ≤ σ := by nlinarith
    have h3 : 0 < Λ * (1 + 64 * n) := by positivity
    have h2 : σ ≤ κ / (Λ * (1 + 64 * n)) := h_step_hyp_62168 ▸ min_le_right _ _
    rw [le_div_iff₀ h3] at h2
    calc Λ * σ ^ 2 * (1 + 64 * n) = σ ^ 2 * (Λ * (1 + 64 * n)) := by ring
      _ ≤ σ * (Λ * (1 + 64 * n)) := mul_le_mul_of_nonneg_right h1 h3.le
      _ ≤ κ := h2
  obtain ⟨C₁, hC₁⟩ := h_scheme_hyp_26 n (σ ^ 2 * l) (σ ^ 2 * Λ) hn (by positivity)
  obtain ⟨χ, δ, hδ, h_step_hyp_21782, hχ, -, h1, hsupp, hK⟩ := ComplexAnalyticNs130.deriv_supp_norm_le_lem n
  obtain ⟨c', hc', h_eq_hyp_5752⟩ := h_step_hyp_40508 n G hG
  intro CoreArithmeticNs966
  have hβ : 0 < σ ^ 2 * l * δ ^ 2 / 8 := by positivity
  obtain ⟨R, τ, h_step_hyp_53540, h_le_hyp_14022, h_le_hyp_8702, hτ1, h_le_hyp_10768, h_eq_hyp_2388, h_eq_hyp_322⟩ := exp_le_lem_170 hn
    (Y := CoreArithmeticNs966 * (n * h_step_hyp_21782 ^ 2 * max C₁ 0) * 4 ^ n * C₂) (D := CoreArithmeticNs966 + 1) (by positivity) hβ h_le_hyp_11494 hc'
    (by have := CoreArithmeticNs966.2; linarith) hδ
  have h_step_hyp_14068 : 0 < R := by linarith
  obtain ⟨N, hN, hcov⟩ := ConvexMeasureNs2006.core_arithmetic_prop_lem_2340 n (2 * R) (by linarith)
  refine ⟨τ, ⟨h_le_hyp_8702, hτ1⟩, ?_⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Tendsto (fun m : ℕ => σ / √(m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hRs : Tendsto (fun m : ℕ => R * (σ / √(m : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using polynomial_rings_eq_of_mvpoly_poly_lem_560.const_mul R
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have h : (0 : ℝ) < m := by exact_mod_cast hm
      exact mul_pos h_step_hyp_14068 (div_pos h_le_hyp_11494 (Real.sqrt_pos.2 h))
  have hθ : 0 < min (r / 100) (r / (2 * (R + 11))) := lt_min (by positivity) (by positivity)
  filter_upwards [hRs.eventually (h_eq_hyp_5752 (1 / (2 * R)) (by positivity)), polynomial_rings_eq_of_mvpoly_poly_lem_560.eventually (gt_mem_nhds hθ),
    eventually_ge_atTop 1] with m h_step_hyp_1450 h_le_hyp_11650 hm1
  generalize h_step_hyp_2560 : σ / √(m : ℝ) = s at h_step_hyp_1450 h_le_hyp_11650
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hs0 : 0 < s := h_step_hyp_2560 ▸ div_pos h_le_hyp_11494 (Real.sqrt_pos.2 hm0)
  have hms : (m : ℝ) * s ^ 2 = σ ^ 2 := by
    rw [← h_step_hyp_2560, div_pow, Real.sq_sqrt hm0.le]
    field_simp
  have h_lt_hyp_524 : s < r / 100 := h_le_hyp_11650.trans_le (min_le_left _ _)
  have h_lt_hyp_96 : (R + 11) * s < r / 2 := by
    have h : s < r / (2 * (R + 11)) := h_le_hyp_11650.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have h_lt_hyp_906 : 0 < R * s := mul_pos h_step_hyp_14068 hs0
  have h_lt_hyp_1190 : 11 * s < r / 2 := by linarith
  obtain ⟨k, y, hk, h_mem_hyp_4320, hdisj, h_cont_eq_hyp⟩ := h_step_hyp_1450
  have h_le_hyp_1738 : 1 / (2 * R) * (R * s) = s / 2 := by field_simp
  have polynomial_rings_eq_lem_148 : ∀ z, dist z y₀ + s < r → closedBall z s ⊆ ball y₀ r := by
    intro z hz x hx
    rw [mem_ball]
    rw [mem_closedBall] at hx
    linarith [dist_triangle x z y₀]
  have h_step_hyp_47996 : ∀ a ∈ G, ∀ z, dist z a < 10 * s → closedBall z s ⊆ ball y₀ r ∧
      sumDef_464 (integralDef_14 ρ s w) z ≤ Λ := by
    intro a ha z hz
    have ha0 : dist a y₀ < r / 2 := (h_measurable_hyp_90 a ha).1
    refine ⟨polynomial_rings_eq_lem_148 z (by linarith [dist_triangle z a y₀]), ?_⟩
    exact (((h_measurable_hyp_90 a ha).2 s ⟨hs0, h_lt_hyp_524⟩).2 z hz).trans h_le_hyp_13046
  have h_integral_mem_hyp : ∀ a ∈ G, ∫⁻ z in ball a (2 * s),
      ENNReal.ofReal (Real.exp ((m : ℝ) * integralDef_14 ρ s w z - (m : ℝ) * w z)) ≤
        ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂ := by
    intro a ha
    have ha0 : dist a y₀ < r / 2 := (h_measurable_hyp_90 a ha).1
    have hsub : ball a (8 * s) ⊆ ball y₀ r := by
      intro x hx
      rw [mem_ball] at hx ⊢
      linarith [dist_triangle x a y₀]
    refine ConvexMeasureNs1704.convex_measure_prop_lem_1300 hL hP hE (W := fun z => (m : ℝ) * w z)
      (S := fun z => (m : ℝ) * integralDef_14 ρ s w z) (L := m * Λ) hs0 (by positivity)
      (complex_analytic_eq_lem_656 h_step_hyp_57654 hsub hm0.le) ?_ ?_ ?_
    · intro z hz
      have hz' : dist z a < 10 * s := by rw [mem_ball] at hz; linarith
      obtain ⟨hcz, matrix_linear_mem_lem_1702⟩ := h_step_hyp_47996 a ha z hz'
      obtain ⟨hcd, -, hlv⟩ := h_step_hyp_52744 s hs0 z hcz matrix_linear_mem_lem_1702
      refine ⟨contDiffAt_const.mul hcd, fun u => ?_⟩
      rw [matrix_linear_eq_lem_3230 hL _ (hcd.of_le (by simp)) u, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlv u).2 hm0.le
    · intro z hz
      have hz' : dist z a < 10 * s := by rw [mem_ball] at hz; linarith
      obtain ⟨hcz, -⟩ := h_step_hyp_47996 a ha z hz'
      exact mul_le_mul_of_nonneg_left (h_eq_hyp_8000.2 s hs0 z hcz).2.1 hm0.le
    · have hg := ((h_measurable_hyp_90 a ha).2 s ⟨hs0, h_lt_hyp_524⟩).1
      have h1 : (m : ℝ) * (integralDef_14 ρ s w a - w a) ≤ m * (Λ * s ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) hm0.le
      calc (m : ℝ) * integralDef_14 ρ s w a - m * w a + 64 * n * (m * Λ) * s ^ 2
          = m * (integralDef_14 ρ s w a - w a) + 64 * n * Λ * (m * s ^ 2) := by ring
        _ ≤ m * (Λ * s ^ 2) + 64 * n * Λ * (m * s ^ 2) := by linarith
        _ = Λ * (m * s ^ 2) * (1 + 64 * n) := by ring
        _ = Λ * σ ^ 2 * (1 + 64 * n) := by rw [hms]
        _ ≤ κ := h_step_hyp_46118
  have h_step_hyp_13806 : ∀ i : Fin k, ∃ g : Space2 n → ℂ, IsSuppSubsetPred4 (ball y₀ r) g ∧
      tsupport g ⊆ closedBall (y i) (R * s / 2) ∧
      (CoreArithmeticNs966 : ENNReal) * mass_2 (ball y₀ r) (fun z => matrixNormSumDef fun j => derivDef_32 g z (convexMeasureDef_898 j)) (fun z => (m : ℝ) * w z) <
        ENNReal.ofReal (τ * m) * mass_2 (ball y₀ r) (fun z => ‖g z‖ ^ 2) (fun z => (m : ℝ) * w z) := by
    intro i
    have h_step_hyp_22812 : dist (y i) y₀ < r / 2 := (h_measurable_hyp_90 _ (h_mem_hyp_4320 i)).1
    have hV : ∀ z ∈ ball (y i) (R * s), ContDiffAt ℝ ∞ (fun x => (m : ℝ) * integralDef_14 ρ s w x) z ∧
        ∀ u, σ ^ 2 * l * matrixNormSumDef u ≤ s ^ 2 * derivDef_60 (fun x => (m : ℝ) * integralDef_14 ρ s w x) z u ∧
          s ^ 2 * derivDef_60 (fun x => (m : ℝ) * integralDef_14 ρ s w x) z u ≤ σ ^ 2 * Λ * matrixNormSumDef u := by
      intro z hz
      obtain ⟨a, ha, hza⟩ := h_cont_eq_hyp i z hz
      rw [h_le_hyp_1738] at hza
      obtain ⟨hcz, matrix_linear_mem_lem_1702⟩ := h_step_hyp_47996 a ha z (by linarith)
      obtain ⟨hcd, -, hlv⟩ := h_step_hyp_52744 s hs0 z hcz matrix_linear_mem_lem_1702
      refine ⟨contDiffAt_const.mul hcd, fun u => ?_⟩
      rw [matrix_linear_eq_lem_3230 hL _ (hcd.of_le (by simp)) u]
      have e : s ^ 2 * ((m : ℝ) * derivDef_60 (integralDef_14 ρ s w) z u) = σ ^ 2 * derivDef_60 (integralDef_14 ρ s w) z u := by
        rw [← hms]; ring
      rw [e, mul_assoc, mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_left (hlv u).1 (sq_nonneg σ),
        mul_le_mul_of_nonneg_left (hlv u).2 (sq_nonneg σ)⟩
    obtain ⟨H, h_step_hyp_52890, h_step_hyp_30206, h_mem_hyp_3654⟩ := ConvexMeasureNs546.convex_measure_prop_of_diff_on_diff_lem_4 hL hC₁ hs0 (by linarith) hV
    have hcb : closedBall (y i) (R * s / 2) ⊆ ball y₀ r := by
      intro x hx
      rw [mem_closedBall] at hx
      rw [mem_ball]
      linarith [dist_triangle x (y i) y₀]
    have hWV : ∀ z ∈ ball (y i) (R * s), (m : ℝ) * w z ≤ (m : ℝ) * integralDef_14 ρ s w z := by
      intro z hz
      have hz' : dist z (y i) < R * s := hz
      have hcz : closedBall z s ⊆ ball y₀ r := polynomial_rings_eq_lem_148 z (by linarith [dist_triangle z (y i) y₀])
      exact mul_le_mul_of_nonneg_left (h_eq_hyp_8000.2 s hs0 z hcz).2.1 hm0.le
    have matrix_linear_exists_lem_288 : ∀ z ∈ ball (y i) ((R - 1) * s), δ * R * s ≤ ‖z - y i‖ →
        ‖H z‖ ^ 2 * Real.exp (-((fun x => (m : ℝ) * integralDef_14 ρ s w x) z)) ≤
          max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by
      intro z hz h_diff_hyp_86
      have hq : δ * R ≤ ‖z - y i‖ / s := by rw [le_div_iff₀ hs0]; exact h_diff_hyp_86
      have matrix_linear_eq_lem_5150 : Real.exp (-(σ ^ 2 * l / 8) * (‖z - y i‖ / s) ^ 2) ≤
          Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by
        apply Real.exp_le_exp.2
        have h0 : 0 ≤ σ ^ 2 * l / 8 := by positivity
        have hsq : (δ * R) ^ 2 ≤ (‖z - y i‖ / s) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
        have := mul_le_mul_of_nonneg_left hsq h0
        have e : -(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2 = -(σ ^ 2 * l / 8 * (δ * R) ^ 2) := by ring
        rw [e]
        linarith
      exact (h_mem_hyp_3654 z hz).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 (le_max_right _ _)))
    obtain ⟨g, h_eq_hyp_538, h_step_hyp_28628, h_step_hyp_30404, h_step_hyp_26044⟩ := complex_analytic_prop_of_diff_on_diff_lem_4 hH hχ h1 hsupp hK (U := ball y₀ r)
      (W := fun z => (m : ℝ) * w z) (V := fun x => (m : ℝ) * integralDef_14 ρ s w x) hs0 h_step_hyp_53540 h_le_hyp_14022
      (by positivity) hcb h_step_hyp_52890 h_step_hyp_30206 matrix_linear_exists_lem_288 hWV
    refine ⟨g, h_eq_hyp_538, h_step_hyp_28628, ?_⟩
    have hcover : ∫⁻ z in ball (y i) (R * s),
        ENNReal.ofReal (Real.exp ((m : ℝ) * integralDef_14 ρ s w z - (m : ℝ) * w z)) ≤
          N * (ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂) := by
      obtain ⟨p, hp⟩ := hcov (s / 2) (by positivity) (y i)
      rw [show 2 * R * (s / 2) = R * s by ring] at hp
      refine integral_le_lem_6 hp fun j coeff_ne_zero_of_val_lem => ?_
      obtain ⟨z, matrix_linear_eq_lem_13028, hz2⟩ := coeff_ne_zero_of_val_lem
      obtain ⟨a, ha, hza⟩ := h_cont_eq_hyp i z matrix_linear_eq_lem_13028
      rw [h_le_hyp_1738] at hza
      have hsub : ball (y i) (R * s) ∩ ball (p j) (s / 2) ⊆ ball a (2 * s) := by
        intro x hx
        have h1 : dist x (p j) < s / 2 := hx.2
        have h2 : dist z (p j) < s / 2 := hz2
        rw [mem_ball]
        linarith [dist_triangle x (p j) a, dist_triangle (p j) z a, dist_comm z (p j)]
      exact (lintegral_mono_set hsub).trans (h_integral_mem_hyp a ha)
    have h_step_hyp_17680 : (CoreArithmeticNs966 : ℝ) * (n * h_step_hyp_21782 ^ 2 * (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2))) *
        N * 4 ^ n * C₂ < τ * R ^ 2 * σ ^ 2 := by
      calc (CoreArithmeticNs966 : ℝ) * (n * h_step_hyp_21782 ^ 2 * (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2))) *
            N * 4 ^ n * C₂
          = CoreArithmeticNs966 * (n * h_step_hyp_21782 ^ 2 * max C₁ 0) * 4 ^ n * C₂ * N *
            Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by ring
        _ ≤ CoreArithmeticNs966 * (n * h_step_hyp_21782 ^ 2 * max C₁ 0) * 4 ^ n * C₂ * (2 * (2 * R) + 3) ^ (2 * n) *
            Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by gcongr
        _ < τ * R ^ 2 * σ ^ 2 := h_eq_hyp_322
    calc (CoreArithmeticNs966 : ENNReal) * mass_2 (ball y₀ r) (fun z => matrixNormSumDef fun j => derivDef_32 g z (convexMeasureDef_898 j))
          (fun z => (m : ℝ) * w z)
        ≤ (CoreArithmeticNs966 : ENNReal) * (ENNReal.ofReal (n * h_step_hyp_21782 ^ 2 *
            (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2)) / (R * s) ^ 2) *
            (N * (ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂))) := by
          gcongr
          exact h_step_hyp_30404.trans (by gcongr)
      _ = ENNReal.ofReal ((CoreArithmeticNs966 : ℝ) * (n * h_step_hyp_21782 ^ 2 *
            (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2)) / (R * s) ^ 2 *
            (N * ((2 * s) ^ (2 * n) * C₂)))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          simp
      _ < ENNReal.ofReal (τ * m * s ^ (2 * n)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (complex_analytic_lt_lem_4 hs0 h_step_hyp_14068 hms h_step_hyp_17680)
      _ = ENNReal.ofReal (τ * m) * ENNReal.ofReal (s ^ (2 * n)) := ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (τ * m) * mass_2 (ball y₀ r) (fun z => ‖g z‖ ^ 2) (fun z => (m : ℝ) * w z) := by
          gcongr
  choose g hg using h_step_hyp_13806
  have hw0 : (m : ℝ) • (w + τ • (0 : Space2 n → ℝ)) = fun z => (m : ℝ) * w z := by
    funext z; simp
  refine ⟨k, g, ?_, fun i => ⟨(hg i).1, y i, ?_, fun z hz => ?_⟩, fun i j hij => ?_, fun i => ?_⟩
  · have hpos : 0 < (R * s) ^ (2 * n) := by positivity
    have h_lt_hyp_638 : (R * s) ^ (2 * n) * (m : ℝ) ^ n = (R * σ) ^ (2 * n) := by
      rw [pow_mul, pow_mul, ← mul_pow, mul_pow R s 2, mul_pow R σ 2, ← hms]; ring
    have h2 : (CoreArithmeticNs966 : ℝ) * τ * (m : ℝ) ^ n * (R * s) ^ (2 * n) ≤ k * (R * s) ^ (2 * n) := by
      calc (CoreArithmeticNs966 : ℝ) * τ * (m : ℝ) ^ n * (R * s) ^ (2 * n) = CoreArithmeticNs966 * τ * (R * σ) ^ (2 * n) := by
            rw [← h_lt_hyp_638]; ring
        _ ≤ (CoreArithmeticNs966 + 1) * τ * (R * σ) ^ (2 * n) := by gcongr; linarith
        _ ≤ c' := h_eq_hyp_2388
        _ ≤ k * (R * s) ^ (2 * n) := hk
    exact le_of_mul_le_mul_right h2 hpos
  · exact ball_subset_ball (half_le_self hr.le) (h_measurable_hyp_90 _ (h_mem_hyp_4320 i)).1
  · have hz' : ‖z - y i‖ ≤ R * s / 2 := by rw [← dist_eq_norm]; exact (hg i).2.1 hz
    calc τ * m * ‖z - y i‖ ^ 2 ≤ τ * m * (R * s / 2) ^ 2 := by gcongr
      _ = τ * (R * σ) ^ 2 / 4 := by rw [mul_pow R σ, ← hms]; ring
      _ ≤ 1 := by rw [div_le_one (by norm_num)]; exact h_le_hyp_10768
  · have hsub : ∀ j, tsupport (g j) ⊆ ball (y j) (R * s) := fun j =>
      (hg j).2.1.trans (closedBall_subset_ball (by linarith))
    exact (hdisj hij).mono (hsub i) (hsub j)
  · rw [hw0]
    exact (hg i).2.2

end Arithmetic2.Hyperbolic
