import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace AuxNs3963

theorem aux_lem_11278 {Y : Type} (f : Y → ℂ) {φ ψ : Y → ℝ} (x : Y) (h : ψ x ≤ φ x) :
    wt f φ x ≤ wt f ψ x := by
  unfold wt
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.2 (neg_le_neg h)

theorem continuous_of_complex_lem_41 {Y : Type} [TopologicalSpace Y] {f : Y → ℂ} {φ : Y → ℝ} {s : Set Y}
    (hf : ContinuousOn f s) (hφ : ContinuousOn φ s) : ContinuousOn (wt f φ) s := by
  unfold wt
  exact ENNReal.continuous_ofReal.comp_continuousOn
    (((continuous_norm.comp_continuousOn hf).pow 2).mul
      (Real.continuous_exp.comp_continuousOn hφ.neg))

end AuxNs3963

theorem AuxNs3963 : auxDef_9397 := by
  intro aux_sym_6199 aux_sym_2253 n Y _ _ C B φ F M hC aux_sym_6184 h_step_1106 h_step_49234 hφc hφa hM hF
  have := hC.borel
  have hG : C.aux_decl_610 := aux_sym_6199.germ n Y C hC
  have hMs : C.MeasurableMeasureIntegralStruct := aux_sym_6199.mass n Y C hC
  have h_step_30557 : ∀ k, B k ⊆ C.base := fun k => h_step_49234 ▸ subset_iUnion B k
  have hS : ∀ k, MeasurableSet (C.p ⁻¹' B k) :=
    fun k => ((h_step_1106 k).preimage hC.cont).measurableSet
  have h_step_6845 : ∀ k, C.p ⁻¹' B k ⊆ C.aux_sym_94 := fun k => preimage_mono (h_step_30557 k)
  have h_step_36882 : ∀ k, (C.aux_decl_105 (B k)).aux_decl_610 :=
    fun k => aux_sym_6199.germ n Y (C.aux_decl_105 (B k)) (hG.restrict (B k) (h_step_1106 k) (h_step_30557 k))
  have hFc : ∀ k, ContinuousOn (F k) (C.p ⁻¹' B k) := fun k =>
    ((h_step_36882 k).smooth ℂ (F k) ((h_step_36882 k).aux_sym_5811 (F k) (hF k).1).1).1
  have hloc : ∀ x ∈ C.aux_sym_94, ∃ s > 0, ∃ b, ∀ᶠ k in atTop,
      DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) s) ∧
        ∀ z ∈ ball (C.p x) s, ‖F k (C.sec x z)‖ ≤ b := by
    intro x hx
    obtain ⟨⟨O, hO, h_step_30374⟩, -⟩ := hC.sec x hx
    have aux_sym_6294 : C.sec x (C.p x) = x := hG.fld_2276 x hx
    have hψ : ContinuousAt (fun ξ => φ 0 (C.sec x ξ)) (C.p x) := by
      have : ContinuousOn (fun ξ => φ 0 (C.sec x ξ)) O :=
        (hφc 0).comp hO.2.2.1 (fun ξ hξ => by
          show C.p (C.sec x ξ) ∈ C.base
          rw [hO.2.2.2 ξ hξ]; exact hO.2.1 hξ)
      exact this.continuousAt (hO.1.mem_nhds h_step_30374)
    have aux_sym_398 : ∀ᶠ ξ in 𝓝 (C.p x), ξ ∈ O ∧ φ 0 (C.sec x ξ) < φ 0 x + 1 := by
      refine (hO.1.eventually_mem h_step_30374).and ?_
      have h0 : φ 0 (C.sec x (C.p x)) < φ 0 x + 1 := by rw [aux_sym_6294]; linarith
      exact hψ.eventually (gt_mem_nhds h0)
    obtain ⟨ρ, hρ, h_step_1489⟩ := Metric.eventually_nhds_iff_ball.1 aux_sym_398
    have h_step_8789 : 0 < ρ / 2 := by positivity
    have h_step_34383 : closedBall (C.p x) (ρ / 2) ⊆ ball (C.p x) ρ := closedBall_subset_ball (by linarith)
    have aux_sym_7472 : ∀ ξ ∈ ball (C.p x) (ρ / 2), ξ ∈ O ∧ φ 0 (C.sec x ξ) < φ 0 x + 1 :=
      fun ξ hξ => h_step_1489 ξ (h_step_34383 (ball_subset_closedBall hξ))
    obtain ⟨K, hK⟩ : ∃ K, closedBall (C.p x) (ρ / 2) ⊆ B K := by
      refine (isCompact_closedBall (C.p x) (ρ / 2)).elim_directed_cover B h_step_1106 ?_ aux_sym_6184.directed_le
      rw [h_step_49234]; exact fun ξ hξ => hO.2.1 (h_step_1489 ξ (h_step_34383 hξ)).1
    have h_step_16355 : C.auxDef_2664 (ball (C.p x) (ρ / 2)) (C.sec x) :=
      ⟨isOpen_ball, fun ξ hξ => hO.2.1 (aux_sym_7472 ξ hξ).1,
        hO.2.2.1.mono (fun ξ hξ => (aux_sym_7472 ξ hξ).1), fun ξ hξ => hO.2.2.2 ξ (aux_sym_7472 ξ hξ).1⟩
    have hV0 : volume (ball (0 : AuxNs5459.AuxStruct22 n) (ρ / 2 / 2)) ≠ 0 :=
      (Metric.measure_ball_pos volume _ (by positivity)).ne'
    have h_step_28709 : volume (ball (0 : AuxNs5459.AuxStruct22 n) (ρ / 2 / 2)) ≠ ⊤ := measure_ball_lt_top.ne
    have hQ : ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M /
        volume (ball (0 : AuxNs5459.AuxStruct22 n) (ρ / 2 / 2)) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.ne) hV0
    refine ⟨ρ / 2 / 2, by positivity, √((ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M /
      volume (ball (0 : AuxNs5459.AuxStruct22 n) (ρ / 2 / 2))).toReal), ?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk
    have h_step_23733 : ball (C.p x) (ρ / 2) ⊆ B k := ball_subset_closedBall.trans (hK.trans (aux_sym_6184 hk))
    have h_step_7523 : (C.aux_decl_105 (B k)).auxDef_2664 (ball (C.p x) (ρ / 2)) (C.sec x) :=
      ⟨h_step_16355.1, h_step_23733, h_step_16355.2.2.1, h_step_16355.2.2.2⟩
    have hdiff : DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) (ρ / 2)) :=
      ((h_step_36882 k).aux_sym_5811 (F k) (hF k).1).2.2 _ _ h_step_7523
    refine ⟨hdiff.mono (ball_subset_ball (by linarith)), fun z hz => ?_⟩
    have h_step_42322 : ball z (ρ / 2 / 2) ⊆ ball (C.p x) (ρ / 2) := by
      intro w hw
      rw [mem_ball] at hw hz ⊢
      calc dist w (C.p x) ≤ dist w z + dist z (C.p x) := dist_triangle _ _ _
        _ < ρ / 2 / 2 + ρ / 2 / 2 := add_lt_add hw hz
        _ = ρ / 2 := by ring
    have h_step_27897 := ((aux_sym_6199.aux_sym_5811 n (ball (C.p x) (ρ / 2)) isOpen_ball).1 _ hdiff).2 z (ρ / 2 / 2)
      (by positivity) h_step_42322
    rw [Measure.addHaar_ball_center] at h_step_27897
    have hint : ∫⁻ w in ball z (ρ / 2 / 2), ENNReal.ofReal (‖(F k ∘ C.sec x) w‖ ^ 2) ≤
        ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M := by
      calc ∫⁻ w in ball z (ρ / 2 / 2), ENNReal.ofReal (‖(F k ∘ C.sec x) w‖ ^ 2)
          ≤ ∫⁻ w in ball (C.p x) (ρ / 2), ENNReal.ofReal (‖(F k ∘ C.sec x) w‖ ^ 2) :=
            lintegral_mono_set h_step_42322
        _ ≤ ∫⁻ w in ball (C.p x) (ρ / 2),
            ENNReal.ofReal (Real.exp (φ 0 x + 1)) * wt (F k) (φ k) (C.sec x w) := by
          refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
          have h1 : φ k (C.sec x w) ≤ φ 0 (C.sec x w) := hφa (Nat.zero_le k) _
          have h2 := (aux_sym_7472 w hw).2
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
            (hMs.aux_sym_6908 _ _ h_step_16355).2 (wt (F k) (φ k))]
        _ ≤ ENNReal.ofReal (Real.exp (φ 0 x + 1)) *
            ∫⁻ y in C.p ⁻¹' B k, wt (F k) (φ k) y ∂C.μ := by
          gcongr
          rintro _ ⟨w, hw, rfl⟩
          show C.p (C.sec x w) ∈ B k
          rw [h_step_16355.2.2.2 w hw]; exact h_step_23733 hw
        _ ≤ _ := by gcongr; exact (hF k).2
    have h5 : ENNReal.ofReal (‖(F k ∘ C.sec x) z‖ ^ 2) ≤ ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M /
        volume (ball (0 : AuxNs5459.AuxStruct22 n) (ρ / 2 / 2)) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl h_step_28709)).2 (h_step_27897.trans hint)
    have aux_sym_10106 := Real.abs_le_sqrt ((ENNReal.ofReal_le_iff_le_toReal hQ).1 h5)
    rwa [abs_norm] at aux_sym_10106
  obtain ⟨G, ν, hν, h_step_52989, hconv⟩ := aux_sym_2253 n Y C F hC hloc
  have h_step_32086 : ContinuousOn G C.aux_sym_94 := (hG.smooth ℂ G (hG.aux_sym_5811 G h_step_52989).1).1
  have h_step_32421 : ∀ j, ∫⁻ y in C.p ⁻¹' B j, wt G (φ j) y ∂C.μ ≤ M := by
    intro j
    have hjm : ∀ k, j ≤ ν (k + j) := fun k => (Nat.le_add_left j k).trans hν.le_apply
    calc ∫⁻ y in C.p ⁻¹' B j, wt G (φ j) y ∂C.μ
        = ∫⁻ y in C.p ⁻¹' B j, liminf (fun k => wt (F (ν (k + j))) (φ j) y) atTop ∂C.μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (hS j)] with y hy
          refine (Tendsto.liminf_eq ?_).symm
          have h1 := (hconv y (h_step_6845 j hy)).comp (tendsto_add_atTop_nat j)
          have h2 : Continuous fun c : ℂ => ENNReal.ofReal (‖c‖ ^ 2 * Real.exp (-φ j y)) :=
            ENNReal.continuous_ofReal.comp ((continuous_norm.pow 2).mul continuous_const)
          exact h2.continuousAt.tendsto.comp h1
      _ ≤ liminf (fun k => ∫⁻ y in C.p ⁻¹' B j, wt (F (ν (k + j))) (φ j) y ∂C.μ) atTop :=
          lintegral_liminf_le' fun k => (AuxNs3963.continuous_of_complex_lem_41
            ((hFc _).mono (preimage_mono (aux_sym_6184 (hjm k)))) ((hφc j).mono (h_step_6845 j))).aemeasurable
              (hS j)
      _ ≤ M := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
          calc ∫⁻ y in C.p ⁻¹' B j, wt (F (ν (k + j))) (φ j) y ∂C.μ
              ≤ ∫⁻ y in C.p ⁻¹' B j, wt (F (ν (k + j))) (φ (ν (k + j))) y ∂C.μ :=
                setLIntegral_mono' (hS j) fun y _ => AuxNs3963.aux_lem_11278 _ y (hφa (hjm k) y)
            _ ≤ ∫⁻ y in C.p ⁻¹' B (ν (k + j)), wt (F (ν (k + j))) (φ (ν (k + j))) y ∂C.μ :=
                lintegral_mono_set (preimage_mono (aux_sym_6184 (hjm k)))
            _ ≤ M := (hF _).2
  refine ⟨G, ν, hν, h_step_52989, hconv, ?_⟩
  have hmono : ∀ y, Monotone fun j => (C.p ⁻¹' B j).indicator (wt G (φ j)) y := by
    intro y i j hij
    dsimp only
    by_cases hy : y ∈ C.p ⁻¹' B i
    · rw [indicator_of_mem hy, indicator_of_mem (preimage_mono (aux_sym_6184 hij) hy)]
      exact AuxNs3963.aux_lem_11278 _ y (hφa hij y)
    · rw [indicator_of_notMem hy]; exact zero_le
  calc ∫⁻ y, ⨆ k, wt G (φ k) y ∂C.μ
      = ∫⁻ y, ⨆ j, (C.p ⁻¹' B j).indicator (wt G (φ j)) y ∂C.μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hMs.fld_2129] with y hy
        have hy' : C.p y ∈ ⋃ k, B k := by rw [h_step_49234]; exact hy
        obtain ⟨J, aux_sym_5952⟩ := mem_iUnion.1 hy'
        refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun j => ?_)
        · refine le_iSup_of_le (max k J) ?_
          show wt G (φ k) y ≤ (C.p ⁻¹' B (max k J)).indicator (wt G (φ (max k J))) y
          have hm : y ∈ C.p ⁻¹' B (max k J) := aux_sym_6184 (le_max_right k J) aux_sym_5952
          rw [indicator_of_mem hm]
          exact AuxNs3963.aux_lem_11278 _ y (hφa (le_max_left k J) y)
        · exact le_iSup_of_le j (indicator_le_self _ _ y)
    _ = ⨆ j, ∫⁻ y, (C.p ⁻¹' B j).indicator (wt G (φ j)) y ∂C.μ :=
        lintegral_iSup' (fun j => (aemeasurable_indicator_iff (hS j)).2
          ((AuxNs3963.continuous_of_complex_lem_41 (h_step_32086.mono (h_step_6845 j)) ((hφc j).mono (h_step_6845 j))).aemeasurable
            (hS j))) (ae_of_all _ hmono)
    _ ≤ M := iSup_le fun j => by rw [lintegral_indicator (hS j)]; exact h_step_32421 j

end aux_sym_5167.aux_sym_7962.AuxNs289
