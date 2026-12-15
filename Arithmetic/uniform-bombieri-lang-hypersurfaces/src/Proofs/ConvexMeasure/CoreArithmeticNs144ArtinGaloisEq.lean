import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs1832

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open Hyperbolic (Space2 derivDef_8 derivDef_32 convexMeasureDef_898)

variable {n : ℕ}

theorem artin_galois_eq_lem_40 (v a a' : Space2 n) : mvpoly_poly_eq_lem_28 v (a + a') = mvpoly_poly_eq_lem_28 v a + mvpoly_poly_eq_lem_28 v a' := by
  simp [mvpoly_poly_eq_lem_28, mul_add, Finset.sum_add_distrib]

theorem convex_measure_eq_zero_lem_980 (v a : Space2 n) (c : ℂ) : mvpoly_poly_eq_lem_28 v (c • a) = conj c * mvpoly_poly_eq_lem_28 v a := by
  simp only [mvpoly_poly_eq_lem_28, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem convex_measure_eq_zero_lem_724 (v : Space2 n) : mvpoly_poly_eq_lem_28 v 0 = 0 := by simp [mvpoly_poly_eq_lem_28]

theorem convex_measure_eq_lem_3232 (v : Space2 n) (c : ℂ) (j : Fin n) : mvpoly_poly_eq_lem_28 v (c • convexMeasureDef_898 j) = v j * conj c := by
  rw [convex_measure_eq_zero_lem_980]
  simp [mvpoly_poly_eq_lem_28, convexMeasureDef_898, Pi.single_apply, mul_comm]

theorem deriv_eq_lem_776 {f g : Space2 n → ℂ} {y : Space2 n} (h : f =ᶠ[𝓝 y] g) (z : Space2 n) :
    derivDef_8 f y z = derivDef_8 g y z := by
  simp only [Hyperbolic.derivDef_8, h.fderiv_eq]

theorem convex_measure_eq_zero_lem_170 (f : Space2 n → Space2 n) (y : Space2 n) (h : f =ᶠ[𝓝 y] 0) :
    sumDef_526 f y = 0 := by
  unfold sumDef_526
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := h.mono fun z hz => by simp [hz]
  rw [deriv_eq_lem_776 hk]
  simp [Hyperbolic.derivDef_8]

theorem convex_measure_eq_lem_1372 (F : DiffSumStruct) (f : Space2 n → Space2 n) (θ : Space2 n → ℂ) (j : Fin n)
    (y : Space2 n) (h : f =ᶠ[𝓝 y] fun z => conj (θ z) • convexMeasureDef_898 j) :
    sumDef_526 f y = conj (derivDef_32 θ y (convexMeasureDef_898 j)) := by
  unfold sumDef_526
  rw [Finset.sum_eq_single j]
  · have hj : (fun z => f z j) =ᶠ[𝓝 y] fun z => conj (θ z) :=
      h.mono fun z hz => by simp [hz, convexMeasureDef_898]
    rw [deriv_eq_lem_776 hj]
    exact (F.star n θ y (convexMeasureDef_898 j)).1
  · intro k _ hk
    have hk' : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
      h.mono fun z hz => by simp [hz, convexMeasureDef_898, hk]
    rw [deriv_eq_lem_776 hk']
    simp [Hyperbolic.derivDef_8]
  · simp

end ConvexMeasureNs1832

namespace ConvexMeasureNs1832

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open Hyperbolic (Space2 derivDef_8 derivDef_32 convexMeasureDef_898)

theorem ideal_exists_of_prime_lem : IsCoreArithmeticEqPred1642 := by
  intro coreArithmeticDef_926 val_fld_3196 n Y _ _ C w v M hC hw h_lt_hyp_888 core_arithmetic_eq_lem_15176 hM hest
  have G : C.ConvexMeasureStruct48 := coreArithmeticDef_926.germ n Y C hC
  have ArtinGaloisNs2070 : C.ContCompactStruct := coreArithmeticDef_926.mass n Y C hC
  have ArtinGaloisNs1316 : C.WittSubspaceWeightsNs4 := coreArithmeticDef_926.form n Y C hC
  have PolynomialRingsNs1186 : DiffSumStruct := coreArithmeticDef_926.first
  have := hC.borel
  have hvc : ContinuousOn v C.matrix_linear_prop_of_mvpoly_poly_lem_2 := (G.smooth (Space2 n) v core_arithmetic_eq_lem_15176).1
  have hsq : ContinuousOn (fun x => ((Real.sqrt (w x) : ℝ) : ℂ)) C.matrix_linear_prop_of_mvpoly_poly_lem_2 :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hw)
  let S : Submodule ℂ (Y → Space2 n) :=
    { carrier := {a | C.Smooth2 a ∧ ∃ K, C.IsCompactEqZeroPred K a}
      add_mem' := by
        rintro a a' ⟨ha, K, hK⟩ ⟨ha', K', hK'⟩
        refine ⟨(ArtinGaloisNs1316.linear a a' 1 ha ha').1, K ∪ K', hK.1.union hK'.1,
          union_subset hK.2.1 hK'.2.1, fun x hx hxK => ?_⟩
        simp only [mem_union, not_or] at hxK
        simp [hK.2.2 x hx hxK.1, hK'.2.2 x hx hxK.2]
      zero_mem' := by
        refine ⟨fun x _ => ?_, ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩
        show ContDiffAt ℝ ∞ (fun _ => (0 : Space2 n)) _
        exact contDiffAt_const
      smul_mem' := by
        rintro c a ⟨ha, K, hK⟩
        refine ⟨(ArtinGaloisNs1316.linear a a c ha ha).2.1, K, hK.1, hK.2.1, fun x hx hxK => ?_⟩
        simp [hK.2.2 x hx hxK] }
  have h_iff_hyp_16 : ∀ a : S, C.Smooth2 (a : Y → Space2 n) ∧ ∃ K, C.IsCompactEqZeroPred K (a : Y → Space2 n) :=
    fun a => a.2
  have h_step_hyp_18170 : ∀ a : S, Integrable (fun x => mvpoly_poly_eq_lem_28 (v x) ((a : Y → Space2 n) x)) C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := h_iff_hyp_16 a
    have hac : ContinuousOn (a : Y → Space2 n) C.matrix_linear_prop_of_mvpoly_poly_lem_2 := (G.smooth (Space2 n) _ ha).1
    have hc : ContinuousOn (fun x => mvpoly_poly_eq_lem_28 (v x) ((a : Y → Space2 n) x)) C.matrix_linear_prop_of_mvpoly_poly_lem_2 := by
      unfold mvpoly_poly_eq_lem_28
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact ((continuous_apply j).comp_continuousOn hvc).mul
        (Complex.continuous_conj.comp_continuousOn ((continuous_apply j).comp_continuousOn hac))
    have h_eq_hyp_1168 : C.IsCompactEqZeroPred K (fun x => mvpoly_poly_eq_lem_28 (v x) ((a : Y → Space2 n) x)) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [hK.2.2 x hx hxK, convex_measure_eq_zero_lem_724]⟩
    exact memLp_one_iff_integrable.1 ((ArtinGaloisNs2070.cont ℂ _ hc).2.1 K 1 h_eq_hyp_1168)
  let D : S → Y → ℂ := fun a x => C.val_iff_lem_160 (a : Y → Space2 n) x * ((Real.sqrt (w x) : ℝ) : ℂ)
  have hD : ∀ a, MemLp (D a) 2 C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := h_iff_hyp_16 a
    obtain ⟨hs, -, h_le_hyp_15204⟩ := ArtinGaloisNs1316.val_iff_lem_160 _ ha
    have hc : ContinuousOn (D a) C.matrix_linear_prop_of_mvpoly_poly_lem_2 := (G.smooth ℂ _ hs).1.mul hsq
    have h_eq_hyp_1168 : C.IsCompactEqZeroPred K (D a) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [D, (h_le_hyp_15204 K hK).2.2 x hx hxK]⟩
    exact (ArtinGaloisNs2070.cont ℂ _ hc).2.1 K 2 h_eq_hyp_1168
  have matrix_linear_le_lem_250 : ∀ a a' : S, D (a + a') =ᵐ[C.μ] D a + D a' := by
    intro a a'
    filter_upwards [ArtinGaloisNs2070.prop_fld_1678] with x hx
    simp only [D, Submodule.coe_add, Pi.add_apply]
    rw [((ArtinGaloisNs1316.linear _ _ 1 (h_iff_hyp_16 a).1 (h_iff_hyp_16 a').1).2.2 x hx).1]
    ring
  have supp_deg_mem_lem : ∀ (c : ℂ) (a : S), D (c • a) =ᵐ[C.μ] c • D a := by
    intro c a
    filter_upwards [ArtinGaloisNs2070.prop_fld_1678] with x hx
    simp only [D, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [((ArtinGaloisNs1316.linear _ _ c (h_iff_hyp_16 a).1 (h_iff_hyp_16 a).1).2.2 x hx).2]
    ring
  let Λ : S →ₗ[ℂ] ℂ :=
    { toFun := fun a => conj (∫ x, mvpoly_poly_eq_lem_28 (v x) ((a : Y → Space2 n) x) ∂C.μ)
      map_add' := fun a a' => by
        simp only [Submodule.coe_add, Pi.add_apply, artin_galois_eq_lem_40]
        rw [integral_add (h_step_hyp_18170 a) (h_step_hyp_18170 a'), map_add]
      map_smul' := fun c a => by
        simp only [Submodule.coe_smul, Pi.smul_apply, convex_measure_eq_zero_lem_980, RingHom.id_apply, smul_eq_mul]
        rw [integral_const_mul, map_mul, Complex.conj_conj] }
  have hbound : ∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := h_iff_hyp_16 a
    have h1 := hest _ K ha hK
    have h2 : ∫ x, ‖C.val_iff_lem_160 (a : Y → Space2 n) x‖ ^ 2 * w x ∂C.μ = ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
      refine integral_congr_ae ?_
      filter_upwards [ArtinGaloisNs2070.prop_fld_1678] with x hx
      simp only [D, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (h_lt_hyp_888 x hx).le]
    rw [← h2]
    simpa [Λ] using h1
  obtain ⟨h, h_log_height_hyp, h_le_hyp_3720, hΛ⟩ := val_fld_3196 Y S C.μ D Λ M hM hD matrix_linear_le_lem_250 supp_deg_mem_lem hbound
  have hum :
      AEStronglyMeasurable (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) C.μ :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable h_log_height_hyp.aestronglyMeasurable).mul
      (ArtinGaloisNs2070.cont ℂ _ hsq).1).neg
  refine ⟨fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ)), ?_, ?_⟩
  · have hint : Integrable (fun x => ‖h x‖ ^ 2) C.μ := h_log_height_hyp.norm.integrable_sq
    calc ∫⁻ x, ENNReal.ofReal (‖-(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))‖ ^ 2 / w x) ∂C.μ
        = ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2) ∂C.μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ArtinGaloisNs2070.prop_fld_1678] with x hx
          have hx0 := h_lt_hyp_888 x hx
          congr 1
          rw [norm_neg, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow,
            sq_abs, Real.sq_sqrt hx0.le]
          field_simp
      _ = ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂C.μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun x => sq_nonneg ‖h x‖)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal h_le_hyp_3720
  intro O σ hσ
  have h_submodule_mem_hyp_12 : MeasurableSet O := hσ.1.measurableSet
  have h_step_hyp_6472 : IsOpen (σ '' O) := (G.deriv_sum_eq_of_analytic_lem O σ hσ).1
  refine ⟨?_, fun θ hθ j => ?_⟩
  · intro ξ hξ
    obtain ⟨r, hr, h_mem_hyp_3644⟩ := Metric.isOpen_iff.1 hσ.1 ξ hξ
    have h_eq_hyp_8564 : ball ξ (r / 2) ⊆ O := (ball_subset_ball (by linarith)).trans h_mem_hyp_3644
    have h_step_hyp_43646 : closure (ball ξ (r / 2)) ⊆ C.base :=
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))).trans
        (h_mem_hyp_3644.trans hσ.2.1)
    have hBc : IsCompact (closure (ball ξ (r / 2))) := isBounded_ball.isCompact_closure
    have h_ne_zero_hyp_1136 : C.IsDiffOnDiffMemPred (ball ξ (r / 2)) σ :=
      ⟨isOpen_ball, h_eq_hyp_8564.trans hσ.2.1, hσ.2.2.1.mono h_eq_hyp_8564, fun z hz => hσ.2.2.2 z (h_eq_hyp_8564 hz)⟩
    obtain ⟨b, hb⟩ := ((ArtinGaloisNs2070.cont ℂ _ hsq).2.2 _ isOpen_ball hBc h_step_hyp_43646).1
    have matrix_linear_eq_lem_7668 : MeasurableSet (C.p ⁻¹' ball ξ (r / 2)) :=
      (isOpen_ball.preimage hC.cont).measurableSet
    have hu : MemLp (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) 2
        (C.μ.restrict (C.p ⁻¹' ball ξ (r / 2))) := by
      refine MemLp.of_le_mul (c := b) (h_log_height_hyp.restrict _) hum.restrict ?_
      filter_upwards [ae_restrict_mem matrix_linear_eq_lem_7668] with x hx
      rw [norm_neg, norm_mul, Complex.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    have hsub : σ '' ball ξ (r / 2) ⊆ C.p ⁻¹' ball ξ (r / 2) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, hσ.2.2.2 z (h_eq_hyp_8564 hz)]
      exact hz
    have hu' := ((ArtinGaloisNs2070.deriv_sum_eq_of_analytic_lem ℂ _ σ _ h_ne_zero_hyp_1136).2 2).1 (hu.mono_measure (Measure.restrict_mono hsub le_rfl))
    have : IsFiniteMeasure (volume.restrict (ball ξ (r / 2))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact ⟨ball ξ (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ (by linarith)),
      hu'.integrable one_le_two⟩
  · obtain ⟨hθs, h_cont_hyp_32, h_mem_hyp_3204⟩ := hθ
    let θ' : Space2 n → Space2 n := fun z => conj (θ z) • convexMeasureDef_898 j
    have h_step_hyp_47890 : ContDiff ℝ ∞ θ' := (Complex.conjCLE.contDiff.comp hθs).smul contDiff_const
    have hsupp : Function.support θ' ⊆ Function.support θ := fun z hz h0 => hz (by simp [θ', h0])
    obtain ⟨h_le_hyp_3996, h_step_hyp_62654, h_step_hyp_55260⟩ :=
      G.lift (Space2 n) O σ θ' hσ h_step_hyp_47890 (h_cont_hyp_32.mono hsupp) ((closure_mono hsupp).trans h_mem_hyp_3204)
    have hmem : C.lift O σ θ' ∈ S := ⟨h_le_hyp_3996, tsupport θ', h_step_hyp_62654⟩
    have hpa : ∀ x, mvpoly_poly_eq_lem_28 (v x) (C.lift O σ θ' x) =
        (σ '' O).indicator (fun x => v x j * θ (C.p x)) x := by
      intro x
      by_cases hx : x ∈ σ '' O
      · simp [CoreArithmeticNs1474.lift, hx, θ', convex_measure_eq_lem_3232]
      · simp [CoreArithmeticNs1474.lift, hx, convex_measure_eq_zero_lem_724]
    have hL : ∫ x, mvpoly_poly_eq_lem_28 (v x) (C.lift O σ θ' x) ∂C.μ = ∫ ξ in O, v (σ ξ) j * θ ξ := by
      rw [integral_congr_ae (ae_of_all _ hpa), integral_indicator h_step_hyp_6472.measurableSet,
        (ArtinGaloisNs2070.deriv_sum_eq_of_analytic_lem ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun h_submodule_mem_hyp_12 fun ξ hξ => by simp [hσ.2.2.2 ξ hξ]
    have hR : ∫ x, h x * D ⟨C.lift O σ θ', hmem⟩ x ∂C.μ =
        ∫ ξ in O, h (σ ξ) * (conj (derivDef_32 θ ξ (convexMeasureDef_898 j)) * ((Real.sqrt (w (σ ξ)) : ℝ) : ℂ)) := by
      have hae : (fun x => h x * D ⟨C.lift O σ θ', hmem⟩ x) =ᵐ[C.μ] (σ '' O).indicator
          (fun x => h x * (conj (derivDef_32 θ (C.p x) (convexMeasureDef_898 j)) * ((Real.sqrt (w x) : ℝ) : ℂ))) := by
        filter_upwards [ArtinGaloisNs2070.prop_fld_1678] with x hx
        by_cases h_eq_hyp_5250 : x ∈ σ '' O
        · rw [indicator_of_mem h_eq_hyp_5250]
          simp only [D, CoreArithmeticNs1474.val_iff_lem_160]
          rw [convex_measure_eq_lem_1372 PolynomialRingsNs1186 _ θ j _ ((h_step_hyp_55260 x hx).1 h_eq_hyp_5250)]
        · rw [indicator_of_notMem h_eq_hyp_5250]
          simp only [D, CoreArithmeticNs1474.val_iff_lem_160]
          rw [convex_measure_eq_zero_lem_170 _ _ ((h_step_hyp_55260 x hx).2 h_eq_hyp_5250)]
          ring
      rw [integral_congr_ae hae, integral_indicator h_step_hyp_6472.measurableSet, (ArtinGaloisNs2070.deriv_sum_eq_of_analytic_lem ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun h_submodule_mem_hyp_12 fun ξ hξ => by simp only [hσ.2.2.2 ξ hξ]
    have h_step_hyp_22346 := hΛ ⟨C.lift O σ θ', hmem⟩
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk] at h_step_hyp_22346
    rw [hL, hR] at h_step_hyp_22346
    have hc := congrArg conj h_step_hyp_22346
    rw [Complex.conj_conj, ← integral_conj] at hc
    simp only [Function.comp_apply]
    rw [hc, ← integral_neg]
    congr 1
    funext ξ
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring

end ConvexMeasureNs1832

theorem ConvexMeasureNs1832 : IsCoreArithmeticEqPred1642 := by
  exact ConvexMeasureNs1832.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.CoreArithmeticNs144
