import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic

private lemma euclid_eq_of_mvpoly_poly_lem_2 {M : ℕ} (p : MvPolynomial (Fin M) ℂ) :
    ContDiff ℂ 1 fun v : Space2 M => MvPolynomial.eval v p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff ℂ 1 fun _ : Space2 M => c)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private lemma mvpoly_poly_eq_lem_864 {M e : ℕ} {p : MvPolynomial (Fin M) ℂ} (hp : p.IsHomogeneous e)
    (c : ℂ) (v : Space2 M) : MvPolynomial.eval (c • v) p = c ^ e * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = e := by
    have := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [IsPolyCoeffNatDegLePred6]
  ring

private lemma norm_le_lem_1186 {N : ℕ} (v : Space2 N) : ‖v‖ ^ 2 ≤ matrixNormSumDef v := by
  have h0 : 0 ≤ matrixNormSumDef v := Finset.sum_nonneg fun i _ => by positivity
  have hle : ‖v‖ ≤ Real.sqrt (matrixNormSumDef v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.le_sqrt (norm_nonneg _) h0]
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef v) ^ 2 := by gcongr
    _ = matrixNormSumDef v := Real.sq_sqrt h0

private lemma norm_sum_le_lem_158 {N : ℕ} (v : Space2 N) : matrixNormSumDef v ≤ N * ‖v‖ ^ 2 := by
  unfold matrixNormSumDef
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma complex_analytic_ne_zero_lem_4 {N : ℕ} (v : Space2 N) : star v ⬝ᵥ v = (matrixNormSumDef v : ℂ) := by
  unfold matrixNormSumDef dotProduct
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.conj_mul']

private lemma polynomial_rings_lt_lem_202 {N : ℕ} {v : Space2 N} (core_arithmetic_eq_lem_15176 : v ≠ 0) : 0 < matrixNormSumDef v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp core_arithmetic_eq_lem_15176
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma norm_eq_lem_150 {N : ℕ} (y V : Space2 N) (c : ℂ) : matrixNormDef y (c • V) = ‖c‖ ^ 2 * matrixNormDef y V := by
  have h1 : matrixNormSumDef (c • V) = ‖c‖ ^ 2 * matrixNormSumDef V := by
    unfold matrixNormSumDef
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_pow]
  unfold matrixNormDef
  rw [h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma deriv_eq_of_diff_lem_64 (hG : CoreArithmeticStruct482) {N : ℕ} {X F : ℂ → Space2 N} {q : ℂ → ℂ}
    (hX : X =ᶠ[𝓝 0] fun z => q z • F z) (hq : DifferentiableAt ℂ q 0) (polynomial_rings_eq_lem_1442 : q 0 ≠ 0)
    (hF : DifferentiableAt ℂ F 0) (hF0 : F 0 ≠ 0) :
    matrixNormDef (X 0) (deriv X 0) = matrixNormDef (F 0) (deriv F 0) := by
  have h0 : X 0 = q 0 • F 0 := hX.eq_of_nhds
  have hd : deriv X 0 = q 0 • deriv F 0 + deriv q 0 • F 0 := by
    rw [hX.deriv_eq]
    exact (hq.hasDerivAt.smul hF.hasDerivAt).deriv
  rw [h0, hd]
  exact (((hG N 0).2 (F 0) hF0).2 (deriv F 0)).2.2.2 (q 0) (deriv q 0) polynomial_rings_eq_lem_1442

private lemma mvpoly_poly_deriv_le_lem_10 (hG : CoreArithmeticStruct482) {M N e : ℕ} (b : Fin N → MvPolynomial (Fin M) ℂ)
    (hb : ∀ i, (b i).IsHomogeneous e) {G : ℂ → Space2 M} (h_eq_hyp_7670 : DifferentiableAt ℂ G 0) (h_ne_zero_hyp_1506 : G 0 ≠ 0)
    (hbG : (fun l => MvPolynomial.eval (G 0) (b l)) ≠ 0) :
    matrixNormDef (fun l => MvPolynomial.eval (G 0) (b l)) (deriv (fun z l => MvPolynomial.eval (G z) (b l)) 0) ≤
      N * ‖fderiv ℂ (fun v : Space2 M => fun l => MvPolynomial.eval v (b l)) (G 0)‖ ^ 2 * matrixNormSumDef (G 0) /
        matrixNormSumDef (fun l => MvPolynomial.eval (G 0) (b l)) * matrixNormDef (G 0) (deriv G 0) := by
  set MatrixLinearNs540 : Space2 M → Space2 N := fun v l => MvPolynomial.eval v (b l) with h_step_hyp_22386
  set v := G 0 with core_arithmetic_eq_lem_15176
  set L := fderiv ℂ MatrixLinearNs540 v with hL
  have val_fld_3706 : ContDiff ℂ 1 MatrixLinearNs540 := contDiff_pi.2 fun l => euclid_eq_of_mvpoly_poly_lem_2 (b l)
  have h_diff_hyp_82 : Differentiable ℂ MatrixLinearNs540 := val_fld_3706.differentiable (by norm_num)
  set κ : ℂ := -(star v ⬝ᵥ deriv G 0) / (matrixNormSumDef v : ℂ) with hκ
  set c : ℂ → ℂ := fun z => 1 + κ * z with hc
  set W : Space2 M := deriv G 0 + κ • v with hW
  have hcd : HasDerivAt c κ 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_mul κ).const_add 1
    convert h using 1
    · rfl
    · simp
  have h_le_hyp_1668 : HasDerivAt (fun z => c z • G z) W 0 := by
    have h := hcd.smul h_eq_hyp_7670.hasDerivAt
    have e : c 0 • deriv G 0 + κ • G 0 = W := by simp [hc, hW, core_arithmetic_eq_lem_15176]
    rw [e] at h
    exact h
  have h_has_deriv_hyp_4 : HasDerivAt (fun z => MatrixLinearNs540 (c z • G z)) (L W) 0 := by
    have h1 := (h_diff_hyp_82 v).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℂ)) h_le_hyp_1668 (by simp [hc, core_arithmetic_eq_lem_15176])
    exact h1
  have h_eq_hyp_4582 : (fun z => MatrixLinearNs540 (c z • G z)) = fun z => c z ^ e • MatrixLinearNs540 (G z) := by
    funext z l
    simp [h_step_hyp_22386, mvpoly_poly_eq_lem_864 (hb l)]
  have h_diff_hyp_104 : DifferentiableAt ℂ (fun z => MatrixLinearNs540 (G z)) 0 := (h_diff_hyp_82 _).comp (0 : ℂ) h_eq_hyp_7670
  have hF0 : MatrixLinearNs540 (G 0) ≠ 0 := hbG
  have h_eq_hyp_5526 : matrixNormDef (MatrixLinearNs540 (G 0)) (deriv (fun z => MatrixLinearNs540 (G z)) 0) = matrixNormDef (MatrixLinearNs540 (G 0)) (L W) := by
    have := deriv_eq_of_diff_lem_64 hG (X := fun z => MatrixLinearNs540 (c z • G z)) (F := fun z => MatrixLinearNs540 (G z))
      (q := fun z => c z ^ e) (Filter.EventuallyEq.of_eq h_eq_hyp_4582) (hcd.differentiableAt.pow e) (by simp [hc]) h_diff_hyp_104 hF0
    rw [← this, h_has_deriv_hyp_4.deriv]
    simp [hc]
  have abs_sum_le_lem_246 : 0 < matrixNormSumDef v := polynomial_rings_lt_lem_202 h_ne_zero_hyp_1506
  have h_lt_hyp_900 : 0 < matrixNormSumDef (MatrixLinearNs540 (G 0)) := polynomial_rings_lt_lem_202 hF0
  have h_step_hyp_7524 : star v ⬝ᵥ W = 0 := by
    rw [hW, dotProduct_add, dotProduct_smul, complex_analytic_ne_zero_lem_4, hκ, smul_eq_mul]
    have : (matrixNormSumDef v : ℂ) ≠ 0 := by exact_mod_cast abs_sum_le_lem_246.ne'
    field_simp
    ring
  have h_mem_hyp_3396 : matrixNormDef v W = matrixNormSumDef W / matrixNormSumDef v := by
    unfold matrixNormDef
    rw [h_step_hyp_7524, norm_zero]
    field_simp
    ring
  have hinv : matrixNormDef v W = matrixNormDef v (deriv G 0) := by
    have := (((hG M 0).2 v h_ne_zero_hyp_1506).2 (deriv G 0)).2.2.2 1 κ one_ne_zero
    simpa [hW] using this
  have hbound : matrixNormDef (MatrixLinearNs540 (G 0)) (L W) ≤ matrixNormSumDef (L W) / matrixNormSumDef (MatrixLinearNs540 (G 0)) :=
    (((hG N 0).2 (MatrixLinearNs540 (G 0)) hF0).2 (L W)).2.2.1
  have coreArithmeticDef_2040 : matrixNormSumDef (L W) ≤ N * ‖L‖ ^ 2 * matrixNormSumDef W := by
    calc matrixNormSumDef (L W) ≤ N * ‖L W‖ ^ 2 := norm_sum_le_lem_158 _
      _ ≤ N * (‖L‖ ^ 2 * ‖W‖ ^ 2) := by
          gcongr
          rw [← mul_pow]
          gcongr
          exact L.le_opNorm W
      _ ≤ N * (‖L‖ ^ 2 * matrixNormSumDef W) := by gcongr; exact norm_le_lem_1186 W
      _ = N * ‖L‖ ^ 2 * matrixNormSumDef W := by ring
  have h_step_hyp_54628 : matrixNormSumDef W = matrixNormSumDef v * matrixNormDef v (deriv G 0) := by
    rw [← hinv, h_mem_hyp_3396]; field_simp
  show matrixNormDef (MatrixLinearNs540 (G 0)) (deriv (fun z => MatrixLinearNs540 (G z)) 0) ≤ N * ‖L‖ ^ 2 * matrixNormSumDef v / matrixNormSumDef (MatrixLinearNs540 (G 0)) * matrixNormDef v (deriv G 0)
  rw [h_eq_hyp_5526]
  calc matrixNormDef (MatrixLinearNs540 (G 0)) (L W) ≤ matrixNormSumDef (L W) / matrixNormSumDef (MatrixLinearNs540 (G 0)) := hbound
    _ ≤ N * ‖L‖ ^ 2 * matrixNormSumDef W / matrixNormSumDef (MatrixLinearNs540 (G 0)) := by gcongr
    _ = N * ‖L‖ ^ 2 * matrixNormSumDef v / matrixNormSumDef (MatrixLinearNs540 (G 0)) * matrixNormDef v (deriv G 0) := by rw [h_step_hyp_54628]; ring

private lemma diff_on_diff_exists_lem_2 {M : ℕ} {S : Set (Space2 M)} (hS : IsClosedNeZeroPred S) {Y : ℂ → Space2 M}
    (hY : DifferentiableOn ℂ Y (ball 0 1)) (h_mem_hyp_274 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ insert 0 S) (h_mem_hyp_2608 : Y 0 ≠ 0) :
    ∃ (G : ℂ → Space2 M) (p : ℂ → ℂ), DifferentiableOn ℂ G (ball 0 (1 / 2)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) ∧ G 0 = Y 0 ∧ DifferentiableAt ℂ p 0 ∧ p 0 = 1 ∧
        Y =ᶠ[𝓝 0] fun z => p z • G z := by
  set U : Set ℂ := closedBall 0 (1 / 2) with hU
  have h_step_hyp_6948 : U ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have h_step_hyp_52078 : AnalyticOnNhd ℂ Y (ball 0 1) := hY.analyticOnNhd isOpen_ball
  have h_mem_hyp_1260 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_cont_hyp_116 : ContinuousAt Y 0 := (h_step_hyp_52078 0 h_mem_hyp_1260).continuousAt
  have h_abs_le_hyp_60 : MeromorphicOn Y (ball 0 1) := h_step_hyp_52078.meromorphicOn
  have h_ne_hyp_282 : meromorphicOrderAt Y 0 ≠ ⊤ := by
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h_abs_le_hyp_60 0 h_mem_hyp_1260)]
    exact nhdsWithin_le_nhds (h_cont_hyp_116.eventually_ne h_mem_hyp_2608)
  have h_step_hyp_30152 : ∀ u : U, meromorphicOrderAt Y u ≠ ⊤ := fun u =>
    h_abs_le_hyp_60.meromorphicOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) 1).isPreconnected h_mem_hyp_1260 (h_step_hyp_6948 u.2) h_ne_hyp_282
  obtain ⟨g, hga, hgne, h_norm_hyp_92⟩ := (h_abs_le_hyp_60.mono_set h_step_hyp_6948).extract_zeros_poles h_step_hyp_30152
    ((MeromorphicOn.divisor Y U).finiteSupport (isCompact_closedBall 0 (1 / 2)))
  set P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ MeromorphicOn.divisor Y U u
  have hnz : Y ⁻¹' {0}ᶜ ∈ codiscreteWithin U :=
    codiscreteWithin_mono h_step_hyp_6948 (h_step_hyp_52078.preimage_zero_mem_codiscreteWithin h_mem_hyp_2608 h_mem_hyp_1260
      ⟨⟨0, h_mem_hyp_1260⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩)
  set T : Set ℂ := {z | Y z = (P • g) z} ∩ Y ⁻¹' {0}ᶜ
  have hT : T ∈ codiscreteWithin U := Filter.inter_mem h_norm_hyp_92 hnz
  have h_step_hyp_17190 : ∀ z ∈ ball (0 : ℂ) (1 / 2), ∀ᶠ w in 𝓝[≠] z, w ∈ T ∧ w ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have h_mem_hyp_1992 : z ∈ U := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hT) z h_mem_hyp_1992
    have h2 : U ∈ 𝓝[≠] z := nhdsWithin_le_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    have h3 : ball (0 : ℂ) 1 ∈ 𝓝[≠] z := nhdsWithin_le_nhds (isOpen_ball.mem_nhds (h_step_hyp_6948 h_mem_hyp_1992))
    filter_upwards [h1, h2, h3] with w hw1 core_arithmetic_exists_lem_718 h_le_hyp_7358
    refine ⟨?_, h_le_hyp_7358⟩
    rcases hw1 with hw1 | hw1
    · exact hw1
    · exact absurd core_arithmetic_exists_lem_718 hw1
  have h_step_hyp_2866 : ∀ z ∈ ball (0 : ℂ) (1 / 2), g z ∈ S := by
    intro z hz
    have h_mem_hyp_1992 : z ∈ U := ball_subset_closedBall hz
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝[≠] z, g w ∈ insert 0 S := by
      filter_upwards [h_step_hyp_17190 z hz] with w ⟨⟨hw1, core_arithmetic_exists_lem_718⟩, h_le_hyp_7358⟩
      have h_step_hyp_40744 : Y w ≠ 0 := core_arithmetic_exists_lem_718
      have h_step_hyp_7718 : Y w = P w • g w := hw1
      have h_eq_hyp_998 : P w ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at h_step_hyp_7718
        exact h_step_hyp_40744 h_step_hyp_7718
      have h_mem_hyp_274 : Y w ∈ S := ((h_mem_hyp_274 w h_le_hyp_7358).resolve_left h_step_hyp_40744)
      have : g w = (P w)⁻¹ • Y w := by rw [h_step_hyp_7718, smul_smul, inv_mul_cancel₀ h_eq_hyp_998, one_smul]
      rw [this]
      exact Or.inr (hS.2.2 _ h_mem_hyp_274 _ (inv_ne_zero h_eq_hyp_998))
    have hmem : g z ∈ insert 0 S :=
      hS.2.1.mem_of_tendsto ((hga z h_mem_hyp_1992).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) matrix_linear_eq_of_mvpoly_poly_lem_12
    exact hmem.resolve_left (hgne ⟨z, h_mem_hyp_1992⟩)
  have h_mem_hyp_1644 : (0 : ℂ) ∈ U := mem_closedBall_self (by norm_num)
  have h_mem_hyp_168 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hgne ⟨0, h_mem_hyp_1644⟩)
  have h_cont_hyp_224 : ContinuousAt g 0 := (hga 0 h_mem_hyp_1644).continuousAt
  have h_diff_hyp_76 : DifferentiableAt ℂ g 0 := (hga 0 h_mem_hyp_1644).differentiableAt
  have h_diff_hyp_68 : DifferentiableAt ℂ Y 0 := (h_step_hyp_52078 0 h_mem_hyp_1260).differentiableAt
  set p₀ : ℂ → ℂ := fun z => Y z i / g z i
  have hgi : ∀ᶠ w in 𝓝 (0 : ℂ), g w i ≠ 0 :=
    ((continuous_apply i).continuousAt.comp h_cont_hyp_224).eventually_ne hi
  have h_diff_hyp_26 : DifferentiableAt ℂ p₀ 0 :=
    (differentiableAt_pi.1 h_diff_hyp_68 i).div (differentiableAt_pi.1 h_diff_hyp_76 i) hi
  have h_step_hyp_62672 : Y =ᶠ[𝓝[≠] 0] fun z => p₀ z • g z := by
    filter_upwards [h_step_hyp_17190 0 h_mem_hyp_168, nhdsWithin_le_nhds hgi] with w ⟨⟨hw1, _⟩, _⟩ hwi
    have h_step_hyp_7718 : Y w = P w • g w := hw1
    have h_step_hyp_46074 : Y w i = P w * g w i := by rw [h_step_hyp_7718]; rfl
    have : p₀ w = P w := by simp only [p₀]; rw [h_step_hyp_46074, mul_div_cancel_right₀ _ hwi]
    rw [this, h_step_hyp_7718]
  have hN : Y =ᶠ[𝓝 0] fun z => p₀ z • g z :=
    (h_cont_hyp_116.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (h_diff_hyp_26.continuousAt.smul h_cont_hyp_224)).1 h_step_hyp_62672
  have h_step_hyp_14862 : Y 0 = p₀ 0 • g 0 := hN.eq_of_nhds
  have hc : p₀ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h_step_hyp_14862
    exact h_mem_hyp_2608 h_step_hyp_14862
  refine ⟨fun z => p₀ 0 • g z, fun z => p₀ z / p₀ 0, ?_, ?_, h_step_hyp_14862.symm, h_diff_hyp_26.div_const _, div_self hc, ?_⟩
  · show DifferentiableOn ℂ (p₀ 0 • g) _
    exact ((hga.differentiableOn).mono ball_subset_closedBall).const_smul _
  · intro z hz
    exact hS.2.2 _ (h_step_hyp_2866 z hz) _ hc
  · filter_upwards [hN] with w hw
    rw [hw, smul_smul, div_mul_cancel₀ _ hc]

private lemma deriv_le_of_diff_on_diff_lem {M : ℕ} {S : Set (Space2 M)} {D : ℝ}
    (hD : ∀ X : ℂ → Space2 M, DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) →
      matrixNormDef (X 0) (deriv X 0) ≤ D)
    {G : ℂ → Space2 M} (hG : DifferentiableOn ℂ G (ball 0 (1 / 2))) (h_step_hyp_45194 : ∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) :
    matrixNormDef (G 0) (deriv G 0) ≤ 4 * D := by
  have hmaps : ∀ w ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * w ∈ ball (0 : ℂ) (1 / 2) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul]
    norm_num
    linarith
  have IsConvexMeasureExistsPred82 : DifferentiableOn ℂ (fun w => G ((1 / 2 : ℂ) * w)) (ball 0 1) :=
    hG.comp (differentiableOn_id.const_mul _) hmaps
  have h_ne_zero_hyp_1506 : DifferentiableAt ℂ G 0 := hG.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have h := hD _ IsConvexMeasureExistsPred82 fun w hw => h_step_hyp_45194 _ (hmaps w hw)
  have hd : deriv (fun w => G ((1 / 2 : ℂ) * w)) 0 = (1 / 2 : ℂ) • deriv G 0 := by
    rw [deriv_comp_mul_left]
    simp
  simp only [mul_zero, hd, norm_eq_lem_150] at h
  norm_num at h
  linarith

theorem polynomial_rings_eq_lem_756 : IsCoreArithmeticEqPred2864 := by
  intro hG hB N n M e C S a b h hS h_step_hyp_33520 he hb hab y hy hhy
  obtain ⟨IsMvpolyPolyExistsPred176, h_mem_hyp_3828⟩ := hB M S hS h_step_hyp_33520
  set A : Space2 N → Space2 M := fun x i => MvPolynomial.eval x (a i)
  set MatrixLinearNs540 : Space2 M → Space2 N := fun v l => MvPolynomial.eval v (b l)
  have combinatoricsGraphDef_90 : ContDiff ℂ 1 A := contDiff_pi.2 fun i => euclid_eq_of_mvpoly_poly_lem_2 (a i)
  have h_step_hyp_16512 : ContDiff ℂ 1 MatrixLinearNs540 := contDiff_pi.2 fun l => euclid_eq_of_mvpoly_poly_lem_2 (b l)
  have h_nat_deg_le_hyp_12 : ContDiff ℂ 1 fun x : Space2 N => MvPolynomial.eval x h := euclid_eq_of_mvpoly_poly_lem_2 h
  have hBA : ∀ x ∈ C.matrix_linear_nonempty_lem_12, MatrixLinearNs540 (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [MatrixLinearNs540, A] using (hab x hx).2 l
  have h_le_hyp_5542 : MatrixLinearNs540 0 = 0 := funext fun l => by
    have := mvpoly_poly_eq_lem_864 (hb l) 0 0
    simpa [MatrixLinearNs540, zero_pow he.ne'] using this
  have h_step_hyp_2322 : ∀ {k : ℕ}, Continuous fun v : Space2 k => matrixNormSumDef v := fun {k} => by
    unfold matrixNormSumDef; fun_prop
  set K : Space2 M → ℝ := fun v => N * ‖fderiv ℂ MatrixLinearNs540 v‖ ^ 2 * matrixNormSumDef v / matrixNormSumDef (MatrixLinearNs540 v)
  have h_step_hyp_2600 : MatrixLinearNs540 (A y) ≠ 0 := by rw [hBA y hy]; exact smul_ne_zero hhy hy.1
  have hKc : ContinuousAt K (A y) := by
    have h1 : Continuous (fderiv ℂ MatrixLinearNs540) := h_step_hyp_16512.continuous_fderiv one_ne_zero
    refine ContinuousAt.div ?_ (h_step_hyp_2322.comp h_step_hyp_16512.continuous).continuousAt (polynomial_rings_lt_lem_202 h_step_hyp_2600).ne'
    exact ((continuousAt_const.mul ((continuous_norm.comp h1).pow 2).continuousAt).mul h_step_hyp_2322.continuousAt)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ x in 𝓝 y, K (A x) ≤ K (A y) + 1 ∧ MvPolynomial.eval x h ≠ 0 := by
    have h1 : ∀ᶠ v in 𝓝 (A y), K v < K (A y) + 1 := hKc.eventually (gt_mem_nhds (lt_add_one _))
    exact (combinatoricsGraphDef_90.continuous.continuousAt.eventually h1 |>.mono fun x hx => hx.le).and
      (h_nat_deg_le_hyp_12.continuous.continuousAt.eventually_ne hhy)
  have h_step_hyp_46254 : ∀ {k : ℕ} (v : Space2 k), 0 ≤ matrixNormSumDef v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have hK0 : 0 ≤ K (A y) + 1 := by
    have : 0 ≤ K (A y) := div_nonneg (mul_nonneg (by positivity) (h_step_hyp_46254 _)) (h_step_hyp_46254 _)
    linarith
  refine ⟨(K (A y) + 1) * (4 * IsMvpolyPolyExistsPred176), ?_⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with x ⟨hxK, hxh⟩
  intro X hX h_step_hyp_61424
  have h_mem_hyp_1338 : x ∈ C.matrix_linear_nonempty_lem_12 := h_step_hyp_61424 ▸ hX.2 0 (mem_ball_self one_pos)
  have h_tot_deg_le_hyp_96 : DifferentiableOn ℂ (fun z => A (X z)) (ball 0 1) :=
    (combinatoricsGraphDef_90.differentiable one_ne_zero).comp_differentiableOn hX.1
  have h_mem_hyp_274 : ∀ z ∈ ball (0 : ℂ) 1, A (X z) ∈ insert 0 S := fun z hz => (hab (X z) (hX.2 z hz)).1
  have h_mem_hyp_2608 : A (X 0) ≠ 0 := by
    intro h0
    have h1 : MatrixLinearNs540 (A x) = 0 := by rw [← h_step_hyp_61424, h0, h_le_hyp_5542]
    rw [hBA x h_mem_hyp_1338] at h1
    exact smul_ne_zero hxh h_mem_hyp_1338.1 h1
  obtain ⟨G, p, h_eq_hyp_7670, h_step_hyp_45194, h_ne_zero_hyp_1506, hpd, hp0, prop_fld_1074⟩ := diff_on_diff_exists_lem_2 hS h_tot_deg_le_hyp_96 h_mem_hyp_274 h_mem_hyp_2608
  have h_diff_hyp_4 : DifferentiableAt ℂ G 0 := h_eq_hyp_7670.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have h_diff_hyp_38 : DifferentiableAt ℂ X 0 := hX.1.differentiableAt (ball_mem_nhds 0 one_pos)
  have h_mem_hyp_440 : G 0 = A x := by rw [h_ne_zero_hyp_1506, h_step_hyp_61424]
  have h_ne_zero_hyp_192 : G 0 ≠ 0 := h_ne_zero_hyp_1506 ▸ h_mem_hyp_2608
  have hF0 : MatrixLinearNs540 (G 0) = MvPolynomial.eval x h • x := by rw [h_mem_hyp_440, hBA x h_mem_hyp_1338]
  have h_step_hyp_42112 : MatrixLinearNs540 (G 0) ≠ 0 := hF0 ▸ smul_ne_zero hxh h_mem_hyp_1338.1
  have h_diff_hyp_104 : DifferentiableAt ℂ (fun z => MatrixLinearNs540 (G z)) 0 := (h_step_hyp_16512.differentiable one_ne_zero (G 0)).comp 0 h_diff_hyp_4
  have h_diff_hyp_100 : DifferentiableAt ℂ (fun z => MvPolynomial.eval (X z) h) 0 :=
    (h_nat_deg_le_hyp_12.differentiable one_ne_zero (X 0)).comp 0 h_diff_hyp_38
  have h_mvpoly_poly_hyp_54 : MvPolynomial.eval (X 0) h ≠ 0 := h_step_hyp_61424 ▸ hxh
  have h_step_hyp_9328 : DifferentiableAt ℂ (fun z => p z ^ e / MvPolynomial.eval (X z) h) 0 := (hpd.pow e).div h_diff_hyp_100 h_mvpoly_poly_hyp_54
  have polynomial_rings_eq_lem_1442 : p 0 ^ e / MvPolynomial.eval (X 0) h ≠ 0 := by simp [hp0, h_mvpoly_poly_hyp_54]
  have h_step_hyp_62548 : X =ᶠ[𝓝 0] fun z => (p z ^ e / MvPolynomial.eval (X z) h) • MatrixLinearNs540 (G z) := by
    filter_upwards [prop_fld_1074, h_diff_hyp_100.continuousAt.eventually_ne h_mvpoly_poly_hyp_54, ball_mem_nhds (0 : ℂ) one_pos] with z hz h_step_hyp_22656 hzb
    have h1 : MatrixLinearNs540 (A (X z)) = MvPolynomial.eval (X z) h • X z := hBA (X z) (hX.2 z hzb)
    have h2 : MatrixLinearNs540 (A (X z)) = p z ^ e • MatrixLinearNs540 (G z) := by
      rw [hz]; funext l; simp [MatrixLinearNs540, mvpoly_poly_eq_lem_864 (hb l)]
    rw [h2] at h1
    rw [div_eq_mul_inv, mul_comm, mul_smul, h1, smul_smul, inv_mul_cancel₀ h_step_hyp_22656, one_smul]
  have core_arithmetic_prop_lem_2390 := deriv_eq_of_diff_lem_64 hG h_step_hyp_62548 h_step_hyp_9328 polynomial_rings_eq_lem_1442 h_diff_hyp_104 h_step_hyp_42112
  have core_arithmetic_prop_lem_2588 := mvpoly_poly_deriv_le_lem_10 hG b hb h_diff_hyp_4 h_ne_zero_hyp_192 h_step_hyp_42112
  have step3 := deriv_le_of_diff_on_diff_lem h_mem_hyp_3828 h_eq_hyp_7670 h_step_hyp_45194
  have h_le_hyp_14 : 0 ≤ matrixNormDef (G 0) (deriv G 0) := (((hG M 0).2 (G 0) h_ne_zero_hyp_192).2 (deriv G 0)).2.1
  calc matrixNormDef x (deriv X 0) = matrixNormDef (MatrixLinearNs540 (G 0)) (deriv (fun z => MatrixLinearNs540 (G z)) 0) := h_step_hyp_61424 ▸ core_arithmetic_prop_lem_2390
    _ ≤ K (G 0) * matrixNormDef (G 0) (deriv G 0) := core_arithmetic_prop_lem_2588
    _ ≤ (K (A y) + 1) * matrixNormDef (G 0) (deriv G 0) := mul_le_mul_of_nonneg_right (h_mem_hyp_440 ▸ hxK) h_le_hyp_14
    _ ≤ (K (A y) + 1) * (4 * IsMvpolyPolyExistsPred176) := mul_le_mul_of_nonneg_left step3 hK0

end Arithmetic2.Hyperbolic
