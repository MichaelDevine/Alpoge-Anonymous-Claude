import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ConvexMeasureNs1260

theorem combinatorics_graph_le_lem_994 {Y : Type} (f : Y → ℂ) {φ ψ : Y → ℝ} (x : Y) (h : ψ x ≤ φ x) :
    wt f φ x ≤ wt f ψ x := by
  unfold wt
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.2 (neg_le_neg h)

theorem cont_prop_lem_96 {Y : Type} [TopologicalSpace Y] {f : Y → ℂ} {φ : Y → ℝ} {s : Set Y}
    (hf : ContinuousOn f s) (hφ : ContinuousOn φ s) : ContinuousOn (wt f φ) s := by
  unfold wt
  exact ENNReal.continuous_ofReal.comp_continuousOn
    (((continuous_norm.comp_continuousOn hf).pow 2).mul
      (Real.continuous_exp.comp_continuousOn hφ.neg))

end ConvexMeasureNs1260

theorem ConvexMeasureNs1260 : IsCoreArithmeticEqPred1986 := by
  intro matrix_linear_eq_lem_7804 val_fld_1192 n Y _ _ C B φ F M hC val_fld_3706 h_step_hyp_1302 h_supp_subset_hyp_34 hφc hφa hM hF
  have := hC.borel
  have hG : C.ConvexMeasureStruct48 := matrix_linear_eq_lem_7804.germ n Y C hC
  have hMs : C.ContCompactStruct := matrix_linear_eq_lem_7804.mass n Y C hC
  have h_subset_hyp_154 : ∀ k, B k ⊆ C.base := fun k => h_supp_subset_hyp_34 ▸ subset_iUnion B k
  have hS : ∀ k, MeasurableSet (C.p ⁻¹' B k) :=
    fun k => ((h_step_hyp_1302 k).preimage hC.cont).measurableSet
  have h_subset_hyp_36 : ∀ k, C.p ⁻¹' B k ⊆ C.matrix_linear_prop_of_mvpoly_poly_lem_2 := fun k => preimage_mono (h_subset_hyp_154 k)
  have h_le_hyp_10348 : ∀ k, (C.core_arithmetic_prop_of_inj_lem (B k)).ConvexMeasureStruct48 :=
    fun k => matrix_linear_eq_lem_7804.germ n Y (C.core_arithmetic_prop_of_inj_lem (B k)) (hG.restrict (B k) (h_step_hyp_1302 k) (h_subset_hyp_154 k))
  have hFc : ∀ k, ContinuousOn (F k) (C.p ⁻¹' B k) := fun k =>
    ((h_le_hyp_10348 k).smooth ℂ (F k) ((h_le_hyp_10348 k).artin_galois_prop_lem_1672 (F k) (hF k).1).1).1
  have hloc : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ∃ s > 0, ∃ b, ∀ᶠ k in atTop,
      DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) s) ∧
        ∀ z ∈ ball (C.p x) s, ‖F k (C.sec x z)‖ ≤ b := by
    intro x hx
    obtain ⟨⟨O, hO, h_eq_hyp_5250⟩, -⟩ := hC.sec x hx
    have ideal_mem_lem_130 : C.sec x (C.p x) = x := hG.prop_fld_1800 x hx
    have hψ : ContinuousAt (fun ξ => φ 0 (C.sec x ξ)) (C.p x) := by
      have : ContinuousOn (fun ξ => φ 0 (C.sec x ξ)) O :=
        (hφc 0).comp hO.2.2.1 (fun ξ hξ => by
          show C.p (C.sec x ξ) ∈ C.base
          rw [hO.2.2.2 ξ hξ]; exact hO.2.1 hξ)
      exact this.continuousAt (hO.1.mem_nhds h_eq_hyp_5250)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ ξ in 𝓝 (C.p x), ξ ∈ O ∧ φ 0 (C.sec x ξ) < φ 0 x + 1 := by
      refine (hO.1.eventually_mem h_eq_hyp_5250).and ?_
      have h0 : φ 0 (C.sec x (C.p x)) < φ 0 x + 1 := by rw [ideal_mem_lem_130]; linarith
      exact hψ.eventually (gt_mem_nhds h0)
    obtain ⟨ρ, hρ, h_step_hyp_1722⟩ := Metric.eventually_nhds_iff_ball.1 matrix_linear_eq_of_mvpoly_poly_lem_12
    have h_lt_hyp_346 : 0 < ρ / 2 := by positivity
    have h_supp_subset_hyp_20 : closedBall (C.p x) (ρ / 2) ⊆ ball (C.p x) ρ := closedBall_subset_ball (by linarith)
    have core_arithmetic_prop_lem_2620 : ∀ ξ ∈ ball (C.p x) (ρ / 2), ξ ∈ O ∧ φ 0 (C.sec x ξ) < φ 0 x + 1 :=
      fun ξ hξ => h_step_hyp_1722 ξ (h_supp_subset_hyp_20 (ball_subset_closedBall hξ))
    obtain ⟨K, hK⟩ : ∃ K, closedBall (C.p x) (ρ / 2) ⊆ B K := by
      refine (isCompact_closedBall (C.p x) (ρ / 2)).elim_directed_cover B h_step_hyp_1302 ?_ val_fld_3706.directed_le
      rw [h_supp_subset_hyp_34]; exact fun ξ hξ => hO.2.1 (h_step_hyp_1722 ξ (h_supp_subset_hyp_20 hξ)).1
    have h_exists_hyp_148 : C.IsDiffOnDiffMemPred (ball (C.p x) (ρ / 2)) (C.sec x) :=
      ⟨isOpen_ball, fun ξ hξ => hO.2.1 (core_arithmetic_prop_lem_2620 ξ hξ).1,
        hO.2.2.1.mono (fun ξ hξ => (core_arithmetic_prop_lem_2620 ξ hξ).1), fun ξ hξ => hO.2.2.2 ξ (core_arithmetic_prop_lem_2620 ξ hξ).1⟩
    have hV0 : volume (ball (0 : Hyperbolic.Space2 n) (ρ / 2 / 2)) ≠ 0 :=
      (Metric.measure_ball_pos volume _ (by positivity)).ne'
    have h_ne_hyp_236 : volume (ball (0 : Hyperbolic.Space2 n) (ρ / 2 / 2)) ≠ ⊤ := measure_ball_lt_top.ne
    have hQ : ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M /
        volume (ball (0 : Hyperbolic.Space2 n) (ρ / 2 / 2)) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.ne) hV0
    refine ⟨ρ / 2 / 2, by positivity, √((ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M /
      volume (ball (0 : Hyperbolic.Space2 n) (ρ / 2 / 2))).toReal), ?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk
    have h_sum_hyp_130 : ball (C.p x) (ρ / 2) ⊆ B k := ball_subset_closedBall.trans (hK.trans (val_fld_3706 hk))
    have h_eq_hyp_1306 : (C.core_arithmetic_prop_of_inj_lem (B k)).IsDiffOnDiffMemPred (ball (C.p x) (ρ / 2)) (C.sec x) :=
      ⟨h_exists_hyp_148.1, h_sum_hyp_130, h_exists_hyp_148.2.2.1, h_exists_hyp_148.2.2.2⟩
    have hdiff : DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) (ρ / 2)) :=
      ((h_le_hyp_10348 k).artin_galois_prop_lem_1672 (F k) (hF k).1).2.2 _ _ h_eq_hyp_1306
    refine ⟨hdiff.mono (ball_subset_ball (by linarith)), fun z hz => ?_⟩
    have h_step_hyp_47840 : ball z (ρ / 2 / 2) ⊆ ball (C.p x) (ρ / 2) := by
      intro w hw
      rw [mem_ball] at hw hz ⊢
      calc dist w (C.p x) ≤ dist w z + dist z (C.p x) := dist_triangle _ _ _
        _ < ρ / 2 / 2 + ρ / 2 / 2 := add_lt_add hw hz
        _ = ρ / 2 := by ring
    have h_cont_hyp_126 := ((matrix_linear_eq_lem_7804.artin_galois_prop_lem_1672 n (ball (C.p x) (ρ / 2)) isOpen_ball).1 _ hdiff).2 z (ρ / 2 / 2)
      (by positivity) h_step_hyp_47840
    rw [Measure.addHaar_ball_center] at h_cont_hyp_126
    have hint : ∫⁻ w in ball z (ρ / 2 / 2), ENNReal.ofReal (‖(F k ∘ C.sec x) w‖ ^ 2) ≤
        ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M := by
      calc ∫⁻ w in ball z (ρ / 2 / 2), ENNReal.ofReal (‖(F k ∘ C.sec x) w‖ ^ 2)
          ≤ ∫⁻ w in ball (C.p x) (ρ / 2), ENNReal.ofReal (‖(F k ∘ C.sec x) w‖ ^ 2) :=
            lintegral_mono_set h_step_hyp_47840
        _ ≤ ∫⁻ w in ball (C.p x) (ρ / 2),
            ENNReal.ofReal (Real.exp (φ 0 x + 1)) * wt (F k) (φ k) (C.sec x w) := by
          refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
          have h1 : φ k (C.sec x w) ≤ φ 0 (C.sec x w) := hφa (Nat.zero_le k) _
          have h2 := (core_arithmetic_prop_lem_2620 w hw).2
          unfold wt
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          have h3 : 1 ≤ Real.exp (φ 0 x + 1) * Real.exp (-φ k (C.sec x w)) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
          have h4 : 0 ≤ ‖F k (C.sec x w)‖ ^ 2 := by positivity
          simp only [Function.comp]
          nlinarith
        _ = ENNReal.ofReal (Real.exp (φ 0 x + 1)) *
            ∫⁻ y in C.sec x '' ball (C.p x) (ρ / 2), wt (F k) (φ k) y ∂C.μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            (hMs.integral_eq_lem_290 _ _ h_exists_hyp_148).2 (wt (F k) (φ k))]
        _ ≤ ENNReal.ofReal (Real.exp (φ 0 x + 1)) *
            ∫⁻ y in C.p ⁻¹' B k, wt (F k) (φ k) y ∂C.μ := by
          gcongr
          rintro _ ⟨w, hw, rfl⟩
          show C.p (C.sec x w) ∈ B k
          rw [h_exists_hyp_148.2.2.2 w hw]; exact h_sum_hyp_130 hw
        _ ≤ _ := by gcongr; exact (hF k).2
    have h5 : ENNReal.ofReal (‖(F k ∘ C.sec x) z‖ ^ 2) ≤ ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M /
        volume (ball (0 : Hyperbolic.Space2 n) (ρ / 2 / 2)) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl h_ne_hyp_236)).2 (h_cont_hyp_126.trans hint)
    have core_arithmetic_eq_lem_23628 := Real.abs_le_sqrt ((ENNReal.ofReal_le_iff_le_toReal hQ).1 h5)
    rwa [abs_norm] at core_arithmetic_eq_lem_23628
  obtain ⟨G, ν, hν, h_step_hyp_59874, hconv⟩ := val_fld_1192 n Y C F hC hloc
  have h_cont_hyp_150 : ContinuousOn G C.matrix_linear_prop_of_mvpoly_poly_lem_2 := (hG.smooth ℂ G (hG.artin_galois_prop_lem_1672 G h_step_hyp_59874).1).1
  have h_integral_hyp_32 : ∀ j, ∫⁻ y in C.p ⁻¹' B j, wt G (φ j) y ∂C.μ ≤ M := by
    intro j
    have hjm : ∀ k, j ≤ ν (k + j) := fun k => (Nat.le_add_left j k).trans hν.le_apply
    calc ∫⁻ y in C.p ⁻¹' B j, wt G (φ j) y ∂C.μ
        = ∫⁻ y in C.p ⁻¹' B j, liminf (fun k => wt (F (ν (k + j))) (φ j) y) atTop ∂C.μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (hS j)] with y hy
          refine (Tendsto.liminf_eq ?_).symm
          have h1 := (hconv y (h_subset_hyp_36 j hy)).comp (tendsto_add_atTop_nat j)
          have h2 : Continuous fun c : ℂ => ENNReal.ofReal (‖c‖ ^ 2 * Real.exp (-φ j y)) :=
            ENNReal.continuous_ofReal.comp ((continuous_norm.pow 2).mul continuous_const)
          exact h2.continuousAt.tendsto.comp h1
      _ ≤ liminf (fun k => ∫⁻ y in C.p ⁻¹' B j, wt (F (ν (k + j))) (φ j) y ∂C.μ) atTop :=
          lintegral_liminf_le' fun k => (ConvexMeasureNs1260.cont_prop_lem_96
            ((hFc _).mono (preimage_mono (val_fld_3706 (hjm k)))) ((hφc j).mono (h_subset_hyp_36 j))).aemeasurable
              (hS j)
      _ ≤ M := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
          calc ∫⁻ y in C.p ⁻¹' B j, wt (F (ν (k + j))) (φ j) y ∂C.μ
              ≤ ∫⁻ y in C.p ⁻¹' B j, wt (F (ν (k + j))) (φ (ν (k + j))) y ∂C.μ :=
                setLIntegral_mono' (hS j) fun y _ => ConvexMeasureNs1260.combinatorics_graph_le_lem_994 _ y (hφa (hjm k) y)
            _ ≤ ∫⁻ y in C.p ⁻¹' B (ν (k + j)), wt (F (ν (k + j))) (φ (ν (k + j))) y ∂C.μ :=
                lintegral_mono_set (preimage_mono (val_fld_3706 (hjm k)))
            _ ≤ M := (hF _).2
  refine ⟨G, ν, hν, h_step_hyp_59874, hconv, ?_⟩
  have hmono : ∀ y, Monotone fun j => (C.p ⁻¹' B j).indicator (wt G (φ j)) y := by
    intro y i j hij
    dsimp only
    by_cases hy : y ∈ C.p ⁻¹' B i
    · rw [indicator_of_mem hy, indicator_of_mem (preimage_mono (val_fld_3706 hij) hy)]
      exact ConvexMeasureNs1260.combinatorics_graph_le_lem_994 _ y (hφa hij y)
    · rw [indicator_of_notMem hy]; exact zero_le
  calc ∫⁻ y, ⨆ k, wt G (φ k) y ∂C.μ
      = ∫⁻ y, ⨆ j, (C.p ⁻¹' B j).indicator (wt G (φ j)) y ∂C.μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hMs.prop_fld_1678] with y hy
        have hy' : C.p y ∈ ⋃ k, B k := by rw [h_supp_subset_hyp_34]; exact hy
        obtain ⟨J, matrix_eq_zero_lem_168⟩ := mem_iUnion.1 hy'
        refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun j => ?_)
        · refine le_iSup_of_le (max k J) ?_
          show wt G (φ k) y ≤ (C.p ⁻¹' B (max k J)).indicator (wt G (φ (max k J))) y
          have hm : y ∈ C.p ⁻¹' B (max k J) := val_fld_3706 (le_max_right k J) matrix_eq_zero_lem_168
          rw [indicator_of_mem hm]
          exact ConvexMeasureNs1260.combinatorics_graph_le_lem_994 _ y (hφa (le_max_left k J) y)
        · exact le_iSup_of_le j (indicator_le_self _ _ y)
    _ = ⨆ j, ∫⁻ y, (C.p ⁻¹' B j).indicator (wt G (φ j)) y ∂C.μ :=
        lintegral_iSup' (fun j => (aemeasurable_indicator_iff (hS j)).2
          ((ConvexMeasureNs1260.cont_prop_lem_96 (h_cont_hyp_150.mono (h_subset_hyp_36 j)) ((hφc j).mono (h_subset_hyp_36 j))).aemeasurable
            (hS j))) (ae_of_all _ hmono)
    _ ≤ M := iSup_le fun j => by rw [lintegral_indicator (hS j)]; exact h_integral_hyp_32 j

end Arithmetic2.MilnorWood.CoreArithmeticNs144
