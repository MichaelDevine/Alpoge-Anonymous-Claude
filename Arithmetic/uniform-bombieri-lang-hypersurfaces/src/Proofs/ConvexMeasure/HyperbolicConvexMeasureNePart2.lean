import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs486ConvexMeasureMeasurable
import Proofs.ConvexMeasure.ConvexMeasureNs1248NormIntegralLe
import Proofs.PolynomialRings.PolynomialRingsNs658DiffContEq
import Proofs.ConvexMeasure.ConvexMeasureNs660Cont46

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic

open ConvexMeasureNs486 ConvexMeasureNs1248 PolynomialRingsNs658 ConvexMeasureNs660

variable {n : ℕ}

private lemma convex_measure_ne_zero_lem_140 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma convex_measure_lt_of_mvpoly_poly_lem (Z : CombinatoricsGraphNs30 n) (a : ℕ) {ξ : Space2 n} (h : MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0) :
    0 < Z.abelian_heights_eq_lem_3072 a ξ := by
  have h2 : 0 < 2 + matrixNormSumDef ξ := by have := convex_measure_ne_zero_lem_140 ξ; linarith
  exact pow_pos (div_pos (norm_pos_iff.mpr h) (pow_pos h2 a)) a

private lemma convex_measure_exists_of_mvpoly_poly_lem (Z : CombinatoricsGraphNs30 n) (a : ℕ) {K : Set (Space2 n)} (hK : IsCompact K)
    (hd : ∀ ξ ∈ K, MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0) : ∃ γ > 0, ∀ ξ ∈ K, γ ≤ Z.abelian_heights_eq_lem_3072 a ξ := by
  rcases K.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · exact ⟨1, one_pos, by simp⟩
  have h2 : Continuous fun ξ : Space2 n => 2 + matrixNormSumDef ξ := by unfold matrixNormSumDef; fun_prop
  have hc : ContinuousOn (Z.abelian_heights_eq_lem_3072 a) K := by
    refine Continuous.continuousOn ?_
    unfold CombinatoricsGraphNs30.abelian_heights_eq_lem_3072
    refine Continuous.pow (Continuous.div (MvPolynomial.continuous_eval _).norm (h2.pow a) fun ξ => ?_) a
    exact pow_ne_zero _ (by have := convex_measure_ne_zero_lem_140 ξ; linarith)
  obtain ⟨x, hx, artin_galois_exists_of_submodule_matrix_lem⟩ := hK.exists_isMinOn coeff_ne_zero_of_val_lem hc
  exact ⟨Z.abelian_heights_eq_lem_3072 a x, convex_measure_lt_of_mvpoly_poly_lem Z a (hd x hx), fun ξ hξ => artin_galois_exists_of_submodule_matrix_lem hξ⟩

private lemma convex_measure_exists_of_compact_lem {f : Space2 n → ℝ} {K U : Set (Space2 n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ∀ y ∈ U, ∃ b, ∀ᶠ z in 𝓝 y, b ≤ f z) : ∃ b, ∀ y ∈ K, b ≤ f y := by
  refine hK.induction_on (p := fun s => ∃ b, ∀ y ∈ s, b ≤ f y) ⟨0, by simp⟩
    (fun s u artin_galois_eq_lem_9628 ⟨b, hb⟩ => ⟨b, fun y hy => hb y (artin_galois_eq_lem_9628 hy)⟩)
    (fun s u ⟨b, hb⟩ ⟨c, hc⟩ => ⟨min b c, fun y hy => hy.elim (fun h => (min_le_left _ _).trans (hb y h))
      (fun h => (min_le_right _ _).trans (hc y h))⟩) (fun y hy => ?_)
  obtain ⟨b, hb⟩ := hf y (hKU hy)
  exact ⟨{z | b ≤ f z}, mem_nhdsWithin_of_mem_nhds hb, b, fun z hz => hz⟩

private lemma convex_measure_eq_zero_of_supp_lem_2 {g : Space2 n → ℂ} {ξ : Space2 n} (hξ : ξ ∉ tsupport g) :
    (matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j)) = 0 := by
  have h0 : fderiv ℝ g ξ = 0 := by
    by_contra h
    exact hξ (support_fderiv_subset ℝ h)
  simp [matrixNormSumDef, derivDef_32, h0]

private lemma norm_integral_le_of_diff_on_diff_lem_6 (hHL : ConvexMeasureNs814) {Ω : Set (Space2 (n + 1))} (h_step_hyp_61992 : IsOpen Ω) {K : Space2 (n + 1) → ℂ}
    (hK : DifferentiableOn ℂ K Ω) (ξ : Space2 n) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ∀ s ∈ ball c ρ, (Fin.cons s ξ : Space2 (n + 1)) ∈ Ω) (Φ : Space2 (n + 1) → ENNReal) {e : ℝ}
    (hΦ : ∀ s ∈ ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2 * e) ≤ Φ (Fin.cons s ξ)) :
    ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2 * e) * NNReal.pi ≤ ∫⁻ s, Φ (Fin.cons s ξ) := by
  calc ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2 * e) * NNReal.pi
      = ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2) * NNReal.pi * ENNReal.ofReal e := by
        rw [ENNReal.ofReal_mul (by positivity)]; ring
    _ ≤ (∫⁻ s in ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2)) * ENNReal.ofReal e := by
        gcongr; exact norm_integral_le_of_diff_on_diff_lem hHL h_step_hyp_61992 hK ξ c hρ hsub
    _ = ∫⁻ s in ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2 * e) := by
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext s; rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ s in ball c ρ, Φ (Fin.cons s ξ) := setLIntegral_mono' measurableSet_ball hΦ
    _ ≤ ∫⁻ s, Φ (Fin.cons s ξ) := setLIntegral_le_lintegral _ _

private lemma integral_le_of_measurable_lem_12 {α : Type} [MeasurableSpace α] {μ : Measure α} {f f₁ f₂ : α → ENNReal}
    (h : ∀ x, f x ≤ 2 * f₁ x + 2 * f₂ x) (hf₁ : AEMeasurable f₁ μ) :
    ∫⁻ x, f x ∂μ ≤ 2 * ∫⁻ x, f₁ x ∂μ + 2 * ∫⁻ x, f₂ x ∂μ := by
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, (2 * f₁ x + 2 * f₂ x) ∂μ := lintegral_mono h
    _ = ∫⁻ x, 2 * f₁ x ∂μ + ∫⁻ x, 2 * f₂ x ∂μ := lintegral_add_left' (hf₁.const_mul 2) _
    _ = _ := by rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]

theorem convex_measure_eq_lem_2360 : IsCoreArithmeticEqPred1734 := by
  intro hL hHL hP h_step_hyp_16000 hS hT n Z
  obtain ⟨Ω, root, a, h_step_hyp_42702, witt_subspace_prop_of_mvpoly_poly_lem_138, h_step_hyp_1860, hdisc⟩ := hT n Z
  have h_step_hyp_61992 : IsOpen Ω := h_step_hyp_42702.1
  have h_mem_hyp_2430 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.matrix_linear_nonempty_lem_12 := fun q hq => (h_step_hyp_1860 q hq).1
  have val_fld_2332 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, 0 < Z.abelian_heights_eq_lem_3072 a p.1 := fun p hp => convex_measure_lt_of_mvpoly_poly_lem Z a hp.2
  have hsq : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, Real.sqrt (Z.abelian_heights_eq_lem_3072 a p.1) ^ 2 = Z.abelian_heights_eq_lem_3072 a p.1 := fun p hp =>
    Real.sq_sqrt (val_fld_2332 p hp).le
  have h_le_hyp_5180 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∀ s ∈ ball p.2 (Real.sqrt (Z.abelian_heights_eq_lem_3072 a p.1)),
      (Fin.cons s p.1 : Space2 (n + 1)) ∈ Ω ∧ root (Fin.cons s p.1) = p.2 := by
    intro p hp s hs
    refine hdisc p hp s ?_
    rw [mem_ball, dist_eq_norm] at hs
    rw [← hsq p hp]
    exact pow_lt_pow_left₀ hs (norm_nonneg _) two_ne_zero
  refine ⟨a, fun U t y₀ r ht hU => ?_⟩
  have h_mem_hyp_2186 : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.matrix_linear_nonempty_lem_12 := ht.2.2
  obtain ⟨γ, hγ, h_le_hyp_2264⟩ := convex_measure_exists_of_mvpoly_poly_lem Z a (isCompact_closedBall y₀ r) fun ξ hξ => (h_mem_hyp_2186 ξ (hU hξ)).2
  obtain ⟨M₀, h_step_hyp_8892⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    (f := fun ξ : Space2 n => (1 + matrixNormSumDef ξ) ^ 2) (by unfold matrixNormSumDef; fun_prop)
  set M := max M₀ 0
  have hM : ∀ ξ ∈ closedBall y₀ r, (1 + matrixNormSumDef ξ) ^ 2 ≤ M := fun ξ hξ =>
    (le_abs_self _).trans ((h_step_hyp_8892 ξ hξ).trans (le_max_left _ _))
  have prop_fld_1538 : 0 ≤ M := le_max_right _ _
  refine ⟨Real.toNNReal (2 * M / γ), fun w l g hw hl hg => ?_⟩
  set S : Set (Space2 (n + 1)) := {q | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)} with h_step_hyp_29150
  set G : Space2 (n + 1) → ℂ := S.indicator fun q => g (Fin.tail q) with h_step_hyp_34592
  set F : Space2 (n + 1) → ℝ := S.indicator fun q =>
    (1 + matrixNormSumDef (Fin.tail q)) ^ 2 / l * matrixNormSumDef fun j => derivDef_32 g (Fin.tail q) (convexMeasureDef_898 j) with h_step_hyp_26032
  set φ : Space2 (n + 1) → ℝ := fun q => l * Real.log (1 + matrixNormSumDef (Fin.tail q)) with h_step_hyp_44674
  set W : Space2 (n + 1) → ℝ := fun q => w (Fin.tail q, root q) with h_step_hyp_22118
  have heq : ∀ q ∈ Ω, Fin.tail q ∈ U → root q = t (Fin.tail q) → ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q') :=
    fun q hq h1 h2 => polynomial_rings_eventually_of_diff_on_diff_lem Z hS h_step_hyp_61992 witt_subspace_prop_of_mvpoly_poly_lem_138 h_mem_hyp_2430 ht hq h1 h2
  have h_step_hyp_22574 : IsConvexMeasureLePred104 Ω W := polynomial_rings_eq_of_diff_on_diff_lem_2 Z hS hL hP h_step_hyp_61992 witt_subspace_prop_of_mvpoly_poly_lem_138 h_mem_hyp_2430 hw
  have hD : CoreArithmeticNs2390 Ω G F φ :=
    abs_mem_of_cont_lem hL h_step_hyp_61992 witt_subspace_prop_of_mvpoly_poly_lem_138.continuousOn ht.1 ht.2.1.continuousOn heq hU hg hl
  obtain ⟨H, hH, hest⟩ := h_step_hyp_16000 (n + 1) Ω G F φ W h_step_hyp_42702 h_step_hyp_22574 hD

  have h_step_hyp_41780 : Continuous fun v : Space2 n => matrixNormSumDef v := by unfold matrixNormSumDef; fun_prop
  have htail : Continuous fun q : Space2 (n + 1) => Fin.tail q := continuous_pi fun i => continuous_apply _
  have h_le_hyp_2284 : ∀ q, 0 ≤ φ q := fun q =>
    mul_nonneg hl.le (Real.log_nonneg (by have := convex_measure_ne_zero_lem_140 (Fin.tail q); linarith))
  have hφc : Continuous φ := continuous_const.mul (Continuous.log (continuous_const.add (h_step_hyp_41780.comp htail))
    fun q => ne_of_gt (by have := convex_measure_ne_zero_lem_140 (Fin.tail q); show (0 : ℝ) < 1 + matrixNormSumDef (Fin.tail q); linarith))
  have h_step_hyp_21888 : UpperSemicontinuousOn (fun q => W q + φ q) Ω :=
    h_step_hyp_22574.1.1.add hφc.continuousOn.upperSemicontinuousOn
  have h_sum_hyp_258 : ∀ f : Space2 (n + 1) → ℝ, mass_2 Ω f (W + φ) =
      ∫⁻ q, Ω.indicator (fun q => ENNReal.ofReal (f q * Real.exp (-(W q + φ q)))) q := fun f => by
    rw [mass_2, lintegral_indicator h_step_hyp_61992.measurableSet]; rfl
  have h_step_hyp_24820 : ∀ K : Space2 (n + 1) → ℝ, ContinuousOn K Ω →
      AEMeasurable (Ω.indicator fun q => ENNReal.ofReal (K q * Real.exp (-(W q + φ q)))) :=
    fun K hK => measurable_exp_eq_of_cont_lem h_step_hyp_61992 hK h_step_hyp_21888
  have h_cont_hyp_150 : ContinuousOn G Ω := hD.1.continuousOn
  have h_ne_zero_hyp_124 : ContinuousOn H Ω := hH.continuousOn
  have hFc : ContinuousOn F Ω := hD.2.2.1
  obtain ⟨b, hb⟩ := convex_measure_exists_of_compact_lem (f := fun ξ => w (ξ, t ξ)) hg.2.1.isCompact
    (hg.2.2.trans (ball_subset_closedBall.trans hU)) fun y hy => (hw U t ht).1.2 y hy
  have matrix_linear_eq_lem_5150 : ∀ ξ ∈ tsupport g, Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + matrixNormSumDef ξ))) ≤ Real.exp (-b) := by
    intro ξ hξ
    have h1 := hb ξ hξ
    have h2 : 0 ≤ l * Real.log (1 + matrixNormSumDef ξ) :=
      mul_nonneg hl.le (Real.log_nonneg (by have := convex_measure_ne_zero_lem_140 ξ; linarith))
    exact Real.exp_le_exp.mpr (by linarith)
  have hfd : Continuous (fderiv ℝ g) := hg.1.continuous_fderiv (by simp)
  have h_cont_hyp_222 : Continuous fun ξ => matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j) := by
    unfold matrixNormSumDef derivDef_32
    exact continuous_finsetSum _ fun j _ => ((((hfd.clm_apply continuous_const).add
      (continuous_const.mul (hfd.clm_apply continuous_const))).div_const 2).norm.pow 2)
  obtain ⟨h_step_hyp_20020, h_step_hyp_61468⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn h_cont_hyp_222.continuousOn
  obtain ⟨h_step_hyp_20372, h_step_hyp_35574⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    (f := fun ξ => ‖g ξ‖ ^ 2) (hg.1.continuous.norm.pow 2).continuousOn
  have h_le_hyp_4568 : ∀ ξ ∈ closedBall y₀ r, (matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j)) ≤ max h_step_hyp_20020 0 := fun ξ hξ =>
    (le_abs_self _).trans ((h_step_hyp_61468 ξ hξ).trans (le_max_left _ _))
  have h_eq_hyp_986 : ∀ ξ ∈ closedBall y₀ r, ‖g ξ‖ ^ 2 ≤ max h_step_hyp_20372 0 := fun ξ hξ =>
    (le_abs_self _).trans ((h_step_hyp_35574 ξ hξ).trans (le_max_left _ _))
  have h_step_hyp_23680 : mass_2 (ball y₀ r) (fun ξ => matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j))
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + matrixNormSumDef ξ)) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball
      (g := fun _ => ENNReal.ofReal (max h_step_hyp_20020 0 * Real.exp (-b))) fun ξ hξ => ?_) ?_
    · apply ENNReal.ofReal_le_ofReal
      beta_reduce
      by_cases h_supp_mem_hyp_46 : ξ ∈ tsupport g
      · exact mul_le_mul (h_le_hyp_4568 ξ (ball_subset_closedBall hξ)) (matrix_linear_eq_lem_5150 ξ h_supp_mem_hyp_46) (Real.exp_pos _).le
          (le_max_right _ _)
      · rw [convex_measure_eq_zero_of_supp_lem_2 h_supp_mem_hyp_46, zero_mul]; exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have h_step_hyp_54598 : mass_2 Ω F (W + φ) ≤ NNReal.pi * (ENNReal.ofReal (M / l) *
      mass_2 (ball y₀ r) (fun ξ => matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j))
        (fun ξ => w (ξ, t ξ) + l * Real.log (1 + matrixNormSumDef ξ))) := by
    rw [h_sum_hyp_258]
    refine (integral_le_of_measurable_norm_lem (h_step_hyp_24820 F hFc) t ((ball y₀ r).indicator fun ξ => ENNReal.ofReal (M / l) *
      ENNReal.ofReal ((matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j)) * Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + matrixNormSumDef ξ)))))
      fun q polynomial_rings_eq_lem_1442 => ?_).trans_eq ?_
    · have h_mem_hyp_2082 : q ∈ Ω := by
        by_contra h; exact polynomial_rings_eq_lem_1442 (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem h_mem_hyp_2082] at polynomial_rings_eq_lem_1442 ⊢
      have h_mem_hyp_2486 : q ∈ S := by
        by_contra h; apply polynomial_rings_eq_lem_1442; simp [h_step_hyp_26032, Set.indicator_of_notMem h]
      have h_mem_hyp_3974 : Fin.tail q ∈ U := h_mem_hyp_2486.1
      have hqt : root q = t (Fin.tail q) := h_mem_hyp_2486.2
      have h_supp_mem_hyp_46 : Fin.tail q ∈ tsupport g := by
        by_contra h; apply polynomial_rings_eq_lem_1442; simp [h_step_hyp_26032, Set.indicator_of_mem h_mem_hyp_2486, convex_measure_eq_zero_of_supp_lem_2 h]
      have h_mem_hyp_2296 : Fin.tail q ∈ ball y₀ r := hg.2.2 h_supp_mem_hyp_46
      refine ⟨?_, ?_⟩
      · rw [← hqt]; exact (h_step_hyp_1860 q h_mem_hyp_2082).2
      · rw [Set.indicator_of_mem h_mem_hyp_2296, ← ENNReal.ofReal_mul (div_nonneg prop_fld_1538 hl.le)]
        apply ENNReal.ofReal_le_ofReal
        simp only [h_step_hyp_26032, Set.indicator_of_mem h_mem_hyp_2486, h_step_hyp_22118, h_step_hyp_44674, hqt]
        have h1 := hM _ (ball_subset_closedBall h_mem_hyp_2296)
        have h2 := convex_measure_ne_zero_lem_140 (fun j => derivDef_32 g (Fin.tail q) (convexMeasureDef_898 j))
        have h3 := Real.exp_pos (-(w (Fin.tail q, t (Fin.tail q)) + l * Real.log (1 + matrixNormSumDef (Fin.tail q))))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hl.le) (mul_nonneg h2 h3.le)
    · rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
  have h_ne_hyp_262 : mass_2 Ω (fun q => ‖G q‖ ^ 2) (W + φ) < ⊤ := by
    rw [h_sum_hyp_258]
    refine lt_of_le_of_lt (integral_le_of_measurable_norm_lem (h_step_hyp_24820 (fun q => ‖G q‖ ^ 2) (h_cont_hyp_150.norm.pow 2)) t
      ((ball y₀ r).indicator fun _ => ENNReal.ofReal (max h_step_hyp_20372 0 * Real.exp (-b))) fun q polynomial_rings_eq_lem_1442 => ?_) ?_
    · have h_mem_hyp_2082 : q ∈ Ω := by
        by_contra h; exact polynomial_rings_eq_lem_1442 (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem h_mem_hyp_2082] at polynomial_rings_eq_lem_1442 ⊢
      have h_mem_hyp_2486 : q ∈ S := by
        by_contra h; apply polynomial_rings_eq_lem_1442; simp [h_step_hyp_34592, Set.indicator_of_notMem h]
      have hqt : root q = t (Fin.tail q) := h_mem_hyp_2486.2
      have h_supp_mem_hyp_46 : Fin.tail q ∈ tsupport g := by
        by_contra h; apply polynomial_rings_eq_lem_1442
        simp [h_step_hyp_34592, Set.indicator_of_mem h_mem_hyp_2486, image_eq_zero_of_notMem_tsupport h]
      have h_mem_hyp_2296 : Fin.tail q ∈ ball y₀ r := hg.2.2 h_supp_mem_hyp_46
      refine ⟨?_, ?_⟩
      · rw [← hqt]; exact (h_step_hyp_1860 q h_mem_hyp_2082).2
      · rw [Set.indicator_of_mem h_mem_hyp_2296]
        apply ENNReal.ofReal_le_ofReal
        simp only [h_step_hyp_34592, Set.indicator_of_mem h_mem_hyp_2486, h_step_hyp_22118, h_step_hyp_44674, hqt]
        exact mul_le_mul (h_eq_hyp_986 _ (ball_subset_closedBall h_mem_hyp_2296)) (matrix_linear_eq_lem_5150 _ h_supp_mem_hyp_46) (Real.exp_pos _).le
          (le_max_right _ _)
    · rw [lintegral_indicator_const measurableSet_ball]
      exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have h_step_hyp_26294 : mass_2 Ω (fun q => ‖H q‖ ^ 2) (W + φ) < ⊤ := by
    have h2 : mass_2 Ω (fun q => ‖H q‖ ^ 2) (W + φ) ≤
        2 * mass_2 Ω (fun q => ‖G q - H q‖ ^ 2) (W + φ) + 2 * mass_2 Ω (fun q => ‖G q‖ ^ 2) (W + φ) := by
      rw [h_sum_hyp_258, h_sum_hyp_258, h_sum_hyp_258]
      refine integral_le_of_measurable_lem_12 (fun q => ?_) (h_step_hyp_24820 (fun q => ‖G q - H q‖ ^ 2) ((h_cont_hyp_150.sub h_ne_zero_hyp_124).norm.pow 2))
      by_cases hq : q ∈ Ω
      · simp only [Set.indicator_of_mem hq]
        have e0 := Real.exp_pos (-(W q + φ q))
        have hn : ‖H q‖ ≤ ‖G q‖ + ‖G q - H q‖ := by
          calc ‖H q‖ = ‖G q - (G q - H q)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        have h_step_hyp_56404 : ‖H q‖ ^ 2 ≤ 2 * ‖G q - H q‖ ^ 2 + 2 * ‖G q‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hn 2
          nlinarith [sq_nonneg (‖G q‖ - ‖G q - H q‖)]
        calc ENNReal.ofReal (‖H q‖ ^ 2 * Real.exp (-(W q + φ q)))
            ≤ ENNReal.ofReal (2 * (‖G q - H q‖ ^ 2 * Real.exp (-(W q + φ q))) +
                2 * (‖G q‖ ^ 2 * Real.exp (-(W q + φ q)))) := by
              apply ENNReal.ofReal_le_ofReal
              have := mul_le_mul_of_nonneg_right h_step_hyp_56404 e0.le
              linarith
          _ = _ := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_mul (by norm_num)]
              simp
      · simp [Set.indicator_of_notMem hq]
    refine lt_of_le_of_lt h2 (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) ?_,
      ENNReal.mul_lt_top (by simp) h_ne_hyp_262⟩)
    refine lt_of_le_of_lt (hest.trans (mul_le_mul_of_nonneg_left h_step_hyp_54598 (by simp))) ?_
    exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_step_hyp_23680))
  have hon : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∀ s ∈ ball p.2 (Real.sqrt (Z.abelian_heights_eq_lem_3072 a p.1)),
      W (Fin.cons s p.1) + φ (Fin.cons s p.1) = w (p.1, p.2) + l * Real.log (1 + matrixNormSumDef p.1) := by
    intro p hp s hs
    simp only [h_step_hyp_22118, h_step_hyp_44674, Fin.tail_cons, (h_le_hyp_5180 p hp s hs).2]
  refine ⟨fun p => H (Fin.cons p.2 p.1), ?_, ?_, ?_⟩
  · intro U' t' ht'
    have mvpoly_poly_coeff_eq_lem_106 : DifferentiableOn ℂ (fun ξ : Space2 n => (Fin.cons (t' ξ) ξ : Space2 (n + 1))) U' := by
      intro ξ hξ
      refine differentiableWithinAt_pi.mpr fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ht'.2.1 ξ hξ
      · simp only [Fin.cons_succ]
        fun_prop
    refine hH.comp mvpoly_poly_coeff_eq_lem_106 fun ξ hξ => ?_
    have hp := ht'.2.2 ξ hξ
    exact (h_le_hyp_5180 _ hp (t' ξ) (mem_ball_self (Real.sqrt_pos.mpr (val_fld_2332 _ hp)))).1
  · refine ⟨(mass_2 Ω (fun q => ‖H q‖ ^ 2) (W + φ)).toNNReal, fun U' t' ht' => ?_⟩
    rw [ENNReal.coe_toNNReal h_step_hyp_26294.ne]
    show mass_2 U' (fun ξ => Z.abelian_heights_eq_lem_3072 a ξ * ‖H (Fin.cons (t' ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t' ξ) + l * Real.log (1 + matrixNormSumDef ξ)) ≤ _
    rw [h_sum_hyp_258, convex_measure_prop_of_measurable_integral_lem_4 (h_step_hyp_24820 (fun q => ‖H q‖ ^ 2) (h_ne_zero_hyp_124.norm.pow 2))]
    refine (setLIntegral_mono' ht'.1.measurableSet fun ξ hξ => ?_).trans (setLIntegral_le_lintegral _ _)
    have hp := ht'.2.2 ξ hξ
    have hρ := Real.sqrt_pos.mpr (val_fld_2332 _ hp)
    have key := norm_integral_le_of_diff_on_diff_lem_6 hHL h_step_hyp_61992 hH ξ (t' ξ) hρ (fun s hs => (h_le_hyp_5180 _ hp s hs).1)
      (Ω.indicator fun q => ENNReal.ofReal (‖H q‖ ^ 2 * Real.exp (-(W q + φ q))))
      (e := Real.exp (-(w (ξ, t' ξ) + l * Real.log (1 + matrixNormSumDef ξ)))) fun s hs => by
        rw [Set.indicator_of_mem (h_le_hyp_5180 _ hp s hs).1, hon _ hp s hs]
    rw [hsq _ hp] at key
    refine le_trans ?_ key
    refine le_mul_of_one_le_right (by simp) ?_
    exact ENNReal.one_le_coe_iff.mpr (by
      rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]; linarith [Real.pi_gt_three])
  · show ENNReal.ofReal l * mass_2 (ball y₀ r) (fun ξ => ‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + matrixNormSumDef ξ)) ≤ ENNReal.ofReal (2 * M / γ) * _
    set X := mass_2 (ball y₀ r) (fun ξ => ‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + matrixNormSumDef ξ))
    set Y := mass_2 (ball y₀ r) (fun ξ => matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j))
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + matrixNormSumDef ξ))
    have hX : ENNReal.ofReal γ * NNReal.pi * X ≤ mass_2 Ω (fun q => ‖G q - H q‖ ^ 2) (W + φ) := by
      rw [h_sum_hyp_258, convex_measure_prop_of_measurable_integral_lem_4 (h_step_hyp_24820 (fun q => ‖G q - H q‖ ^ 2) ((h_cont_hyp_150.sub h_ne_zero_hyp_124).norm.pow 2))]
      simp only [X, mass_2]
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))]
      refine (setLIntegral_mono' measurableSet_ball fun ξ hξ => ?_).trans (setLIntegral_le_lintegral _ _)
      have h_mem_hyp_1244 : ξ ∈ U := hU (ball_subset_closedBall hξ)
      have hp := h_mem_hyp_2186 ξ h_mem_hyp_1244
      have hρ := Real.sqrt_pos.mpr (val_fld_2332 _ hp)
      have key := norm_integral_le_of_diff_on_diff_lem_6 hHL h_step_hyp_61992 ((differentiableOn_const (g ξ)).sub hH) ξ (t ξ) hρ
        (fun s hs => (h_le_hyp_5180 _ hp s hs).1)
        (Ω.indicator fun q => ENNReal.ofReal (‖G q - H q‖ ^ 2 * Real.exp (-(W q + φ q))))
        (e := Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + matrixNormSumDef ξ)))) fun s hs => by
          have hm := h_le_hyp_5180 _ hp s hs
          have hS' : (Fin.cons s ξ : Space2 (n + 1)) ∈ S := ⟨by simpa using h_mem_hyp_1244, by simpa using hm.2⟩
          rw [Set.indicator_of_mem hm.1, hon _ hp s hs]
          simp only [h_step_hyp_34592, Set.indicator_of_mem hS', Fin.tail_cons]
          rfl
      rw [hsq _ hp] at key
      have core_arithmetic_eq_lem_15176 : ‖((fun _ : Space2 (n + 1) => g ξ) - H) (Fin.cons (t ξ) ξ)‖ = ‖g ξ - H (Fin.cons (t ξ) ξ)‖ := rfl
      rw [core_arithmetic_eq_lem_15176] at key
      refine le_trans (le_of_eq ?_) (le_trans (?_ : ENNReal.ofReal (γ * (‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2 *
        Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + matrixNormSumDef ξ))))) * NNReal.pi ≤ _) key)
      · rw [ENNReal.ofReal_mul hγ.le]; ring
      · gcongr ?_ * _
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (h_le_hyp_2264 ξ (ball_subset_closedBall hξ)) (by positivity)
    have h0 : ENNReal.ofReal γ * NNReal.pi ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr hγ).ne' (ENNReal.coe_pos.mpr NNReal.pi_pos).ne'
    have htop : ENNReal.ofReal γ * NNReal.pi ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    have e1 : ENNReal.ofReal l * ENNReal.ofReal (M / l) = ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_mul hl.le]; congr 1; field_simp
    have e2 : ENNReal.ofReal γ * ENNReal.ofReal (2 * M / γ) = 2 * ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_mul hγ.le, show γ * (2 * M / γ) = 2 * M by field_simp,
        ENNReal.ofReal_mul (by norm_num)]
      simp
    have key : (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal l * X) ≤
        (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal (2 * M / γ) * Y) := by
      calc (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal l * X)
          = ENNReal.ofReal l * (ENNReal.ofReal γ * NNReal.pi * X) := by ring
        _ ≤ ENNReal.ofReal l * (2 * (NNReal.pi * (ENNReal.ofReal (M / l) * Y))) := by
          exact mul_le_mul_of_nonneg_left (hX.trans (hest.trans (mul_le_mul_of_nonneg_left h_step_hyp_54598 (by simp))))
            (by simp)
        _ = 2 * NNReal.pi * (ENNReal.ofReal l * ENNReal.ofReal (M / l)) * Y := by ring
        _ = NNReal.pi * (ENNReal.ofReal γ * ENNReal.ofReal (2 * M / γ)) * Y := by rw [e1, e2]; ring
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_iff_right h0 htop).mp key

end Arithmetic2.Hyperbolic
