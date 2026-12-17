import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasurableMeasureIntegralEq8
import Proofs.Measure.MeasureIntegralComplexLe2
import Proofs.Measure.MeasureMvpolyComplex
import Proofs.Measure.MeasureMatrixComplex3

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459

open MeasurableMeasureNs27 MeasureIntegralNs23 MeasureMvpolyNs10 MeasureMatrixNs16

variable {n : ℕ}

private lemma aux_sym_7220 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma aux_lt_lem_519 (Z : aux_sym_280 n) (a : ℕ) {ξ : AuxStruct22 n} (h : MvPolynomial.eval ξ Z.aux_sym_8326 ≠ 0) :
    0 < Z.aux_sym_10411 a ξ := by
  have h2 : 0 < 2 + aux_sym_1914 ξ := by have := aux_sym_7220 ξ; linarith
  exact pow_pos (div_pos (norm_pos_iff.mpr h) (pow_pos h2 a)) a

private lemma le_of_mvpoly_compact_lem (Z : aux_sym_280 n) (a : ℕ) {K : Set (AuxStruct22 n)} (hK : IsCompact K)
    (hd : ∀ ξ ∈ K, MvPolynomial.eval ξ Z.aux_sym_8326 ≠ 0) : ∃ γ > 0, ∀ ξ ∈ K, γ ≤ Z.aux_sym_10411 a ξ := by
  rcases K.eq_empty_or_nonempty with rfl | aux_sym_8036
  · exact ⟨1, one_pos, by simp⟩
  have h2 : Continuous fun ξ : AuxStruct22 n => 2 + aux_sym_1914 ξ := by unfold aux_sym_1914; fun_prop
  have hc : ContinuousOn (Z.aux_sym_10411 a) K := by
    refine Continuous.continuousOn ?_
    unfold aux_sym_280.aux_sym_10411
    refine Continuous.pow (Continuous.div (MvPolynomial.continuous_eval _).norm (h2.pow a) fun ξ => ?_) a
    exact pow_ne_zero _ (by have := aux_sym_7220 ξ; linarith)
  obtain ⟨x, hx, aux_sym_2099⟩ := hK.exists_isMinOn aux_sym_8036 hc
  exact ⟨Z.aux_sym_10411 a x, aux_lt_lem_519 Z a (hd x hx), fun ξ hξ => aux_sym_2099 hξ⟩

private lemma le_of_eventually_nhds_lem_4 {f : AuxStruct22 n → ℝ} {K U : Set (AuxStruct22 n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ∀ y ∈ U, ∃ b, ∀ᶠ z in 𝓝 y, b ≤ f z) : ∃ b, ∀ y ∈ K, b ≤ f y := by
  refine hK.induction_on (p := fun s => ∃ b, ∀ y ∈ s, b ≤ f y) ⟨0, by simp⟩
    (fun s u aux_sym_10045 ⟨b, hb⟩ => ⟨b, fun y hy => hb y (aux_sym_10045 hy)⟩)
    (fun s u ⟨b, hb⟩ ⟨c, hc⟩ => ⟨min b c, fun y hy => hy.elim (fun h => (min_le_left _ _).trans (hb y h))
      (fun h => (min_le_right _ _).trans (hc y h))⟩) (fun y hy => ?_)
  obtain ⟨b, hb⟩ := hf y (hKU hy)
  exact ⟨{z | b ≤ f z}, mem_nhdsWithin_of_mem_nhds hb, b, fun z hz => hz⟩

private lemma eq_zero_of_complex_lem_55 {g : AuxStruct22 n → ℂ} {ξ : AuxStruct22 n} (hξ : ξ ∉ tsupport g) :
    (aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j)) = 0 := by
  have h0 : fderiv ℝ g ξ = 0 := by
    by_contra h
    exact hξ (support_fderiv_subset ℝ h)
  simp [aux_sym_1914, aux_sym_1609, h0]

private lemma aux_le_lem_4182 (hHL : AuxNs2591) {Ω : Set (AuxStruct22 (n + 1))} (h_step_54887 : IsOpen Ω) {K : AuxStruct22 (n + 1) → ℂ}
    (hK : DifferentiableOn ℂ K Ω) (ξ : AuxStruct22 n) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ∀ s ∈ ball c ρ, (Fin.cons s ξ : AuxStruct22 (n + 1)) ∈ Ω) (Φ : AuxStruct22 (n + 1) → ENNReal) {e : ℝ}
    (hΦ : ∀ s ∈ ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2 * e) ≤ Φ (Fin.cons s ξ)) :
    ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2 * e) * NNReal.pi ≤ ∫⁻ s, Φ (Fin.cons s ξ) := by
  calc ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2 * e) * NNReal.pi
      = ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2) * NNReal.pi * ENNReal.ofReal e := by
        rw [ENNReal.ofReal_mul (by positivity)]; ring
    _ ≤ (∫⁻ s in ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2)) * ENNReal.ofReal e := by
        gcongr; exact integral_dist_le_of_complex_lem hHL h_step_54887 hK ξ c hρ hsub
    _ = ∫⁻ s in ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2 * e) := by
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext s; rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ s in ball c ρ, Φ (Fin.cons s ξ) := setLIntegral_mono' measurableSet_ball hΦ
    _ ≤ ∫⁻ s, Φ (Fin.cons s ξ) := setLIntegral_le_lintegral _ _

private lemma integral_le_of_measurable_measure_lem_3 {α : Type} [MeasurableSpace α] {μ : Measure α} {f f₁ f₂ : α → ENNReal}
    (h : ∀ x, f x ≤ 2 * f₁ x + 2 * f₂ x) (hf₁ : AEMeasurable f₁ μ) :
    ∫⁻ x, f x ∂μ ≤ 2 * ∫⁻ x, f₁ x ∂μ + 2 * ∫⁻ x, f₂ x ∂μ := by
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, (2 * f₁ x + 2 * f₂ x) ∂μ := lintegral_mono h
    _ = ∫⁻ x, 2 * f₁ x ∂μ + ∫⁻ x, 2 * f₂ x ∂μ := lintegral_add_left' (hf₁.const_mul 2) _
    _ = _ := by rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]

theorem aux_lem_10303 : auxDef_8063 := by
  intro hL hHL hP h_step_14123 hS hT n Z
  obtain ⟨Ω, root, a, h_step_37712, aux_sym_5102, h_step_1614, hdisc⟩ := hT n Z
  have h_step_54887 : IsOpen Ω := h_step_37712.1
  have h_step_31441 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.aux_sym_8060 := fun q hq => (h_step_1614 q hq).1
  have aux_sym_3898 : ∀ p ∈ Z.aux_sym_8060, 0 < Z.aux_sym_10411 a p.1 := fun p hp => aux_lt_lem_519 Z a hp.2
  have hsq : ∀ p ∈ Z.aux_sym_8060, Real.sqrt (Z.aux_sym_10411 a p.1) ^ 2 = Z.aux_sym_10411 a p.1 := fun p hp =>
    Real.sq_sqrt (aux_sym_3898 p hp).le
  have h_step_18584 : ∀ p ∈ Z.aux_sym_8060, ∀ s ∈ ball p.2 (Real.sqrt (Z.aux_sym_10411 a p.1)),
      (Fin.cons s p.1 : AuxStruct22 (n + 1)) ∈ Ω ∧ root (Fin.cons s p.1) = p.2 := by
    intro p hp s hs
    refine hdisc p hp s ?_
    rw [mem_ball, dist_eq_norm] at hs
    rw [← hsq p hp]
    exact pow_lt_pow_left₀ hs (norm_nonneg _) two_ne_zero
  refine ⟨a, fun U t y₀ r ht hU => ?_⟩
  have h_step_28423 : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.aux_sym_8060 := ht.2.2
  obtain ⟨γ, hγ, h_step_8316⟩ := le_of_mvpoly_compact_lem Z a (isCompact_closedBall y₀ r) fun ξ hξ => (h_step_28423 ξ (hU hξ)).2
  obtain ⟨M₀, h_step_7816⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    (f := fun ξ : AuxStruct22 n => (1 + aux_sym_1914 ξ) ^ 2) (by unfold aux_sym_1914; fun_prop)
  set M := max M₀ 0
  have hM : ∀ ξ ∈ closedBall y₀ r, (1 + aux_sym_1914 ξ) ^ 2 ≤ M := fun ξ hξ =>
    (le_abs_self _).trans ((h_step_7816 ξ hξ).trans (le_max_left _ _))
  have aux_sym_7333 : 0 ≤ M := le_max_right _ _
  refine ⟨Real.toNNReal (2 * M / γ), fun w l g hw hl hg => ?_⟩
  set S : Set (AuxStruct22 (n + 1)) := {q | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)} with h_step_25761
  set G : AuxStruct22 (n + 1) → ℂ := S.indicator fun q => g (Fin.tail q) with h_step_30488
  set F : AuxStruct22 (n + 1) → ℝ := S.indicator fun q =>
    (1 + aux_sym_1914 (Fin.tail q)) ^ 2 / l * aux_sym_1914 fun j => aux_sym_1609 g (Fin.tail q) (aux_decl_1015 j) with h_step_23018
  set φ : AuxStruct22 (n + 1) → ℝ := fun q => l * Real.log (1 + aux_sym_1914 (Fin.tail q)) with h_step_39452
  set W : AuxStruct22 (n + 1) → ℝ := fun q => w (Fin.tail q, root q) with h_step_19561
  have heq : ∀ q ∈ Ω, Fin.tail q ∈ U → root q = t (Fin.tail q) → ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q') :=
    fun q hq h1 h2 => eventually_nhds_eq_of_complex_lem_7 Z hS h_step_54887 aux_sym_5102 h_step_31441 ht hq h1 h2
  have h_step_19967 : complexDistDef_23 Ω W := of_complex_deriv_lem_24 Z hS hL hP h_step_54887 aux_sym_5102 h_step_31441 hw
  have hD : AuxNs4074 Ω G F φ :=
    log_indicator_eq_of_complex_lem hL h_step_54887 aux_sym_5102.continuousOn ht.1 ht.2.1.continuousOn heq hU hg hl
  obtain ⟨H, hH, hest⟩ := h_step_14123 (n + 1) Ω G F φ W h_step_37712 h_step_19967 hD

  have h_step_36865 : Continuous fun v : AuxStruct22 n => aux_sym_1914 v := by unfold aux_sym_1914; fun_prop
  have htail : Continuous fun q : AuxStruct22 (n + 1) => Fin.tail q := continuous_pi fun i => continuous_apply _
  have h_step_8382 : ∀ q, 0 ≤ φ q := fun q =>
    mul_nonneg hl.le (Real.log_nonneg (by have := aux_sym_7220 (Fin.tail q); linarith))
  have hφc : Continuous φ := continuous_const.mul (Continuous.log (continuous_const.add (h_step_36865.comp htail))
    fun q => ne_of_gt (by have := aux_sym_7220 (Fin.tail q); show (0 : ℝ) < 1 + aux_sym_1914 (Fin.tail q); linarith))
  have h_step_19353 : UpperSemicontinuousOn (fun q => W q + φ q) Ω :=
    h_step_19967.1.1.add hφc.continuousOn.upperSemicontinuousOn
  have h_step_42243 : ∀ f : AuxStruct22 (n + 1) → ℝ, aux_sym_127 Ω f (W + φ) =
      ∫⁻ q, Ω.indicator (fun q => ENNReal.ofReal (f q * Real.exp (-(W q + φ q)))) q := fun f => by
    rw [aux_sym_127, lintegral_indicator h_step_54887.measurableSet]; rfl
  have h_step_21967 : ∀ K : AuxStruct22 (n + 1) → ℝ, ContinuousOn K Ω →
      AEMeasurable (Ω.indicator fun q => ENNReal.ofReal (K q * Real.exp (-(W q + φ q)))) :=
    fun K hK => measurable_exp_of_continuous_lem h_step_54887 hK h_step_19353
  have h_step_32086 : ContinuousOn G Ω := hD.1.continuousOn
  have h_step_3871 : ContinuousOn H Ω := hH.continuousOn
  have hFc : ContinuousOn F Ω := hD.2.2.1
  obtain ⟨b, hb⟩ := le_of_eventually_nhds_lem_4 (f := fun ξ => w (ξ, t ξ)) hg.2.1.isCompact
    (hg.2.2.trans (ball_subset_closedBall.trans hU)) fun y hy => (hw U t ht).1.2 y hy
  have aux_sym_4200 : ∀ ξ ∈ tsupport g, Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + aux_sym_1914 ξ))) ≤ Real.exp (-b) := by
    intro ξ hξ
    have h1 := hb ξ hξ
    have h2 : 0 ≤ l * Real.log (1 + aux_sym_1914 ξ) :=
      mul_nonneg hl.le (Real.log_nonneg (by have := aux_sym_7220 ξ; linarith))
    exact Real.exp_le_exp.mpr (by linarith)
  have hfd : Continuous (fderiv ℝ g) := hg.1.continuous_fderiv (by simp)
  have h_step_44651 : Continuous fun ξ => aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j) := by
    unfold aux_sym_1914 aux_sym_1609
    exact continuous_finsetSum _ fun j _ => ((((hfd.clm_apply continuous_const).add
      (continuous_const.mul (hfd.clm_apply continuous_const))).div_const 2).norm.pow 2)
  obtain ⟨h_step_17714, h_step_54393⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn h_step_44651.continuousOn
  obtain ⟨h_step_18025, h_step_31362⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    (f := fun ξ => ‖g ξ‖ ^ 2) (hg.1.continuous.norm.pow 2).continuousOn
  have h_step_16601 : ∀ ξ ∈ closedBall y₀ r, (aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j)) ≤ max h_step_17714 0 := fun ξ hξ =>
    (le_abs_self _).trans ((h_step_54393 ξ hξ).trans (le_max_left _ _))
  have h_step_5815 : ∀ ξ ∈ closedBall y₀ r, ‖g ξ‖ ^ 2 ≤ max h_step_18025 0 := fun ξ hξ =>
    (le_abs_self _).trans ((h_step_31362 ξ hξ).trans (le_max_left _ _))
  have h_step_20973 : aux_sym_127 (ball y₀ r) (fun ξ => aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j))
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + aux_sym_1914 ξ)) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball
      (g := fun _ => ENNReal.ofReal (max h_step_17714 0 * Real.exp (-b))) fun ξ hξ => ?_) ?_
    · apply ENNReal.ofReal_le_ofReal
      beta_reduce
      by_cases h_step_25785 : ξ ∈ tsupport g
      · exact mul_le_mul (h_step_16601 ξ (ball_subset_closedBall hξ)) (aux_sym_4200 ξ h_step_25785) (Real.exp_pos _).le
          (le_max_right _ _)
      · rw [eq_zero_of_complex_lem_55 h_step_25785, zero_mul]; exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have h_step_48354 : aux_sym_127 Ω F (W + φ) ≤ NNReal.pi * (ENNReal.ofReal (M / l) *
      aux_sym_127 (ball y₀ r) (fun ξ => aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j))
        (fun ξ => w (ξ, t ξ) + l * Real.log (1 + aux_sym_1914 ξ))) := by
    rw [h_step_42243]
    refine (integral_nnreal_le_of_measurable_lem_4 (h_step_21967 F hFc) t ((ball y₀ r).indicator fun ξ => ENNReal.ofReal (M / l) *
      ENNReal.ofReal ((aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j)) * Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + aux_sym_1914 ξ)))))
      fun q aux_sym_2439 => ?_).trans_eq ?_
    · have h_step_27023 : q ∈ Ω := by
        by_contra h; exact aux_sym_2439 (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem h_step_27023] at aux_sym_2439 ⊢
      have h_step_32101 : q ∈ S := by
        by_contra h; apply aux_sym_2439; simp [h_step_23018, Set.indicator_of_notMem h]
      have h_step_51167 : Fin.tail q ∈ U := h_step_32101.1
      have hqt : root q = t (Fin.tail q) := h_step_32101.2
      have h_step_25785 : Fin.tail q ∈ tsupport g := by
        by_contra h; apply aux_sym_2439; simp [h_step_23018, Set.indicator_of_mem h_step_32101, eq_zero_of_complex_lem_55 h]
      have h_step_29888 : Fin.tail q ∈ ball y₀ r := hg.2.2 h_step_25785
      refine ⟨?_, ?_⟩
      · rw [← hqt]; exact (h_step_1614 q h_step_27023).2
      · rw [Set.indicator_of_mem h_step_29888, ← ENNReal.ofReal_mul (div_nonneg aux_sym_7333 hl.le)]
        apply ENNReal.ofReal_le_ofReal
        simp only [h_step_23018, Set.indicator_of_mem h_step_32101, h_step_19561, h_step_39452, hqt]
        have h1 := hM _ (ball_subset_closedBall h_step_29888)
        have h2 := aux_sym_7220 (fun j => aux_sym_1609 g (Fin.tail q) (aux_decl_1015 j))
        have h3 := Real.exp_pos (-(w (Fin.tail q, t (Fin.tail q)) + l * Real.log (1 + aux_sym_1914 (Fin.tail q))))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hl.le) (mul_nonneg h2 h3.le)
    · rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
  have h_step_31417 : aux_sym_127 Ω (fun q => ‖G q‖ ^ 2) (W + φ) < ⊤ := by
    rw [h_step_42243]
    refine lt_of_le_of_lt (integral_nnreal_le_of_measurable_lem_4 (h_step_21967 (fun q => ‖G q‖ ^ 2) (h_step_32086.norm.pow 2)) t
      ((ball y₀ r).indicator fun _ => ENNReal.ofReal (max h_step_18025 0 * Real.exp (-b))) fun q aux_sym_2439 => ?_) ?_
    · have h_step_27023 : q ∈ Ω := by
        by_contra h; exact aux_sym_2439 (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem h_step_27023] at aux_sym_2439 ⊢
      have h_step_32101 : q ∈ S := by
        by_contra h; apply aux_sym_2439; simp [h_step_30488, Set.indicator_of_notMem h]
      have hqt : root q = t (Fin.tail q) := h_step_32101.2
      have h_step_25785 : Fin.tail q ∈ tsupport g := by
        by_contra h; apply aux_sym_2439
        simp [h_step_30488, Set.indicator_of_mem h_step_32101, image_eq_zero_of_notMem_tsupport h]
      have h_step_29888 : Fin.tail q ∈ ball y₀ r := hg.2.2 h_step_25785
      refine ⟨?_, ?_⟩
      · rw [← hqt]; exact (h_step_1614 q h_step_27023).2
      · rw [Set.indicator_of_mem h_step_29888]
        apply ENNReal.ofReal_le_ofReal
        simp only [h_step_30488, Set.indicator_of_mem h_step_32101, h_step_19561, h_step_39452, hqt]
        exact mul_le_mul (h_step_5815 _ (ball_subset_closedBall h_step_29888)) (aux_sym_4200 _ h_step_25785) (Real.exp_pos _).le
          (le_max_right _ _)
    · rw [lintegral_indicator_const measurableSet_ball]
      exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have h_step_23236 : aux_sym_127 Ω (fun q => ‖H q‖ ^ 2) (W + φ) < ⊤ := by
    have h2 : aux_sym_127 Ω (fun q => ‖H q‖ ^ 2) (W + φ) ≤
        2 * aux_sym_127 Ω (fun q => ‖G q - H q‖ ^ 2) (W + φ) + 2 * aux_sym_127 Ω (fun q => ‖G q‖ ^ 2) (W + φ) := by
      rw [h_step_42243, h_step_42243, h_step_42243]
      refine integral_le_of_measurable_measure_lem_3 (fun q => ?_) (h_step_21967 (fun q => ‖G q - H q‖ ^ 2) ((h_step_32086.sub h_step_3871).norm.pow 2))
      by_cases hq : q ∈ Ω
      · simp only [Set.indicator_of_mem hq]
        have e0 := Real.exp_pos (-(W q + φ q))
        have hn : ‖H q‖ ≤ ‖G q‖ + ‖G q - H q‖ := by
          calc ‖H q‖ = ‖G q - (G q - H q)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        have h_step_49918 : ‖H q‖ ^ 2 ≤ 2 * ‖G q - H q‖ ^ 2 + 2 * ‖G q‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hn 2
          nlinarith [sq_nonneg (‖G q‖ - ‖G q - H q‖)]
        calc ENNReal.ofReal (‖H q‖ ^ 2 * Real.exp (-(W q + φ q)))
            ≤ ENNReal.ofReal (2 * (‖G q - H q‖ ^ 2 * Real.exp (-(W q + φ q))) +
                2 * (‖G q‖ ^ 2 * Real.exp (-(W q + φ q)))) := by
              apply ENNReal.ofReal_le_ofReal
              have := mul_le_mul_of_nonneg_right h_step_49918 e0.le
              linarith
          _ = _ := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_mul (by norm_num)]
              simp
      · simp [Set.indicator_of_notMem hq]
    refine lt_of_le_of_lt h2 (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) ?_,
      ENNReal.mul_lt_top (by simp) h_step_31417⟩)
    refine lt_of_le_of_lt (hest.trans (mul_le_mul_of_nonneg_left h_step_48354 (by simp))) ?_
    exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_step_20973))
  have hon : ∀ p ∈ Z.aux_sym_8060, ∀ s ∈ ball p.2 (Real.sqrt (Z.aux_sym_10411 a p.1)),
      W (Fin.cons s p.1) + φ (Fin.cons s p.1) = w (p.1, p.2) + l * Real.log (1 + aux_sym_1914 p.1) := by
    intro p hp s hs
    simp only [h_step_19561, h_step_39452, Fin.tail_cons, (h_step_18584 p hp s hs).2]
  refine ⟨fun p => H (Fin.cons p.2 p.1), ?_, ?_, ?_⟩
  · intro U' t' ht'
    have aux_sym_5060 : DifferentiableOn ℂ (fun ξ : AuxStruct22 n => (Fin.cons (t' ξ) ξ : AuxStruct22 (n + 1))) U' := by
      intro ξ hξ
      refine differentiableWithinAt_pi.mpr fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ht'.2.1 ξ hξ
      · simp only [Fin.cons_succ]
        fun_prop
    refine hH.comp aux_sym_5060 fun ξ hξ => ?_
    have hp := ht'.2.2 ξ hξ
    exact (h_step_18584 _ hp (t' ξ) (mem_ball_self (Real.sqrt_pos.mpr (aux_sym_3898 _ hp)))).1
  · refine ⟨(aux_sym_127 Ω (fun q => ‖H q‖ ^ 2) (W + φ)).toNNReal, fun U' t' ht' => ?_⟩
    rw [ENNReal.coe_toNNReal h_step_23236.ne]
    show aux_sym_127 U' (fun ξ => Z.aux_sym_10411 a ξ * ‖H (Fin.cons (t' ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t' ξ) + l * Real.log (1 + aux_sym_1914 ξ)) ≤ _
    rw [h_step_42243, integral_complex_eq_of_measurable_lem_2 (h_step_21967 (fun q => ‖H q‖ ^ 2) (h_step_3871.norm.pow 2))]
    refine (setLIntegral_mono' ht'.1.measurableSet fun ξ hξ => ?_).trans (setLIntegral_le_lintegral _ _)
    have hp := ht'.2.2 ξ hξ
    have hρ := Real.sqrt_pos.mpr (aux_sym_3898 _ hp)
    have key := aux_le_lem_4182 hHL h_step_54887 hH ξ (t' ξ) hρ (fun s hs => (h_step_18584 _ hp s hs).1)
      (Ω.indicator fun q => ENNReal.ofReal (‖H q‖ ^ 2 * Real.exp (-(W q + φ q))))
      (e := Real.exp (-(w (ξ, t' ξ) + l * Real.log (1 + aux_sym_1914 ξ)))) fun s hs => by
        rw [Set.indicator_of_mem (h_step_18584 _ hp s hs).1, hon _ hp s hs]
    rw [hsq _ hp] at key
    refine le_trans ?_ key
    refine le_mul_of_one_le_right (by simp) ?_
    exact ENNReal.one_le_coe_iff.mpr (by
      rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]; linarith [Real.pi_gt_three])
  · show ENNReal.ofReal l * aux_sym_127 (ball y₀ r) (fun ξ => ‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + aux_sym_1914 ξ)) ≤ ENNReal.ofReal (2 * M / γ) * _
    set X := aux_sym_127 (ball y₀ r) (fun ξ => ‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + aux_sym_1914 ξ))
    set Y := aux_sym_127 (ball y₀ r) (fun ξ => aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j))
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + aux_sym_1914 ξ))
    have hX : ENNReal.ofReal γ * NNReal.pi * X ≤ aux_sym_127 Ω (fun q => ‖G q - H q‖ ^ 2) (W + φ) := by
      rw [h_step_42243, integral_complex_eq_of_measurable_lem_2 (h_step_21967 (fun q => ‖G q - H q‖ ^ 2) ((h_step_32086.sub h_step_3871).norm.pow 2))]
      simp only [X, aux_sym_127]
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))]
      refine (setLIntegral_mono' measurableSet_ball fun ξ hξ => ?_).trans (setLIntegral_le_lintegral _ _)
      have h_step_15269 : ξ ∈ U := hU (ball_subset_closedBall hξ)
      have hp := h_step_28423 ξ h_step_15269
      have hρ := Real.sqrt_pos.mpr (aux_sym_3898 _ hp)
      have key := aux_le_lem_4182 hHL h_step_54887 ((differentiableOn_const (g ξ)).sub hH) ξ (t ξ) hρ
        (fun s hs => (h_step_18584 _ hp s hs).1)
        (Ω.indicator fun q => ENNReal.ofReal (‖G q - H q‖ ^ 2 * Real.exp (-(W q + φ q))))
        (e := Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + aux_sym_1914 ξ)))) fun s hs => by
          have hm := h_step_18584 _ hp s hs
          have hS' : (Fin.cons s ξ : AuxStruct22 (n + 1)) ∈ S := ⟨by simpa using h_step_15269, by simpa using hm.2⟩
          rw [Set.indicator_of_mem hm.1, hon _ hp s hs]
          simp only [h_step_30488, Set.indicator_of_mem hS', Fin.tail_cons]
          rfl
      rw [hsq _ hp] at key
      have aux_sym_6589 : ‖((fun _ : AuxStruct22 (n + 1) => g ξ) - H) (Fin.cons (t ξ) ξ)‖ = ‖g ξ - H (Fin.cons (t ξ) ξ)‖ := rfl
      rw [aux_sym_6589] at key
      refine le_trans (le_of_eq ?_) (le_trans (?_ : ENNReal.ofReal (γ * (‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2 *
        Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + aux_sym_1914 ξ))))) * NNReal.pi ≤ _) key)
      · rw [ENNReal.ofReal_mul hγ.le]; ring
      · gcongr ?_ * _
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (h_step_8316 ξ (ball_subset_closedBall hξ)) (by positivity)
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
          exact mul_le_mul_of_nonneg_left (hX.trans (hest.trans (mul_le_mul_of_nonneg_left h_step_48354 (by simp))))
            (by simp)
        _ = 2 * NNReal.pi * (ENNReal.ofReal l * ENNReal.ofReal (M / l)) * Y := by ring
        _ = NNReal.pi * (ENNReal.ofReal γ * ENNReal.ofReal (2 * M / γ)) * Y := by rw [e1, e2]; ring
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_iff_right h0 htop).mp key

end aux_sym_5167.AuxNs5459
