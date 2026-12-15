import Proofs.CoreArithmetic.OrderCoreArithmeticEq
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open MeasureTheory Set Filter Topology

namespace Arithmetic2.MilnorWood.Order

private theorem cont_mem_lem_24 {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {π : Z → X} {Ω : Set X} (hπ : IsCoveringMapOn π Ω) {x : ℝ → X} {l : ℝ} (hl : 0 < l)
    (hx : ContinuousOn x (Icc 0 l)) (h_mem_hyp_2324 : ∀ θ ∈ Icc 0 l, x θ ∈ Ω) (z₀ : Z) (hz₀ : π z₀ = x 0) :
    ∃ γ : ℝ → Z, Continuous γ ∧ ∀ θ ∈ Icc 0 l, π (γ θ) = x θ := by
  have hmem : ∀ t : unitInterval, l * (t : ℝ) ∈ Icc 0 l := fun t =>
    ⟨mul_nonneg hl.le t.2.1, mul_le_of_le_one_right hl.le t.2.2⟩
  let γ₁ : C(unitInterval, Ω) :=
    ⟨fun t => ⟨x (l * t), h_mem_hyp_2324 _ (hmem t)⟩,
      ((hx.comp_continuous (continuous_const.mul continuous_subtype_val) hmem).subtype_mk _)⟩
  have hz : π z₀ ∈ Ω := hz₀ ▸ h_mem_hyp_2324 0 ⟨le_rfl, hl.le⟩
  obtain ⟨Γ, hΓ, -⟩ := hπ.isCoveringMap_restrictPreimage.exists_path_lifts γ₁ ⟨z₀, hz⟩
    (Subtype.ext (by simp [γ₁, hz₀]))
  refine ⟨fun θ => (Γ (projIcc 0 1 zero_le_one (θ / l))).1, continuous_subtype_val.comp
    (Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const l))), ?_⟩
  intro θ hθ
  have h2 : θ / l ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hθ.1 hl.le, (div_le_one hl).2 hθ.2⟩
  have h1 := congrArg Subtype.val (congrFun hΓ (projIcc 0 1 zero_le_one (θ / l)))
  simp only [Function.comp_apply, Set.restrictPreimage, γ₁, ContinuousMap.coe_mk,
    projIcc_of_mem _ h2, MapsTo.val_restrict_apply] at h1
  show π (Γ (projIcc 0 1 zero_le_one (θ / l))).1 = x θ
  rw [projIcc_of_mem _ h2, h1, mul_div_cancel₀ θ hl.ne']

theorem convex_measure_eq_lem_664 : IsCoreArithmeticEqPred786 := by
  intro _ h_not_hyp_146 htrace X Z G T _ _ _ _ _ C π c w μ a u x η l m hC hπ hconn hl hx hη hxC hxl hm
  obtain ⟨ha, hμ, -⟩ := htrace X Z G T C π c w μ a u hC hπ hconn
  obtain ⟨-, -, -, h_step_hyp_13034, h_step_hyp_11336⟩ := h_not_hyp_146 X Z G C π hC hπ
  have h0 : (0 : ℝ) ∈ Icc 0 l := ⟨le_rfl, hl.le⟩
  have hlm : l ∈ Icc 0 l := ⟨hl.le, le_rfl⟩
  obtain ⟨z₀, hz₀⟩ := hπ.surj (x 0) (hxC 0 h0).1
  obtain ⟨γ, hγ, hγx⟩ :=
    cont_mem_lem_24 hπ.covering hl hx (fun θ hθ => (hxC θ hθ).1) z₀ hz₀
  have h_le_hyp_8336 : π (γ 0) ∈ C.Ω := (hγx 0 h0).symm ▸ (hxC 0 h0).1
  obtain ⟨g, hg, -⟩ := hπ.trans (γ 0) (γ l) h_le_hyp_8336 (by rw [hγx l hlm, hγx 0 h0, hxl])
  obtain ⟨b, hb⟩ := hm γ hγ.continuousOn hγx g hg.symm
  set h : ℝ → ℝ := fun θ => u (γ θ) b with hh
  have IsTensorLiouvillePropPred10 : h l - h 0 = -m := by
    have h_ne_zero_hyp_186 : π (g • γ 0) ∈ C.Ω := (hπ.inv g (γ 0)).symm ▸ h_le_hyp_8336
    have e1 := hconn.shift (g • γ 0) b (g • b) m h_ne_zero_hyp_186 hb
    have e2 := hconn.inv g (γ 0) b h_le_hyp_8336
    simp only [hh, ← hg]
    linarith
  have hloc : ∀ val_fld_6330 ∈ Icc 0 l, ∃ φ : ℂ → ℝ, (∀ᶠ θ in 𝓝[Icc 0 l] val_fld_6330, h θ = φ (η θ)) ∧
      DifferentiableAt ℝ φ (η val_fld_6330) ∧ ‖a (x val_fld_6330) + fderiv ℝ φ (η val_fld_6330)‖ ^ 2 ≤ μ (x val_fld_6330) := by
    intro val_fld_6330 hθ₀
    have hz : π (γ val_fld_6330) ∈ C.Ω := (hγx val_fld_6330 hθ₀).symm ▸ (hxC val_fld_6330 hθ₀).1
    have hp : ∀ θ ∈ Icc 0 l, C.p (π (γ θ)) 0 = η θ := fun θ hθ => by
      rw [hγx θ hθ]; exact (hxC θ hθ).2
    obtain ⟨O, τ, hτ, hO, h_eq_hyp_4402⟩ := h_step_hyp_13034 (γ val_fld_6330) hz
    rw [hp val_fld_6330 hθ₀] at hO h_eq_hyp_4402
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := ((h_step_hyp_11336 O τ hτ).2.1 (η val_fld_6330) hO).1
    rw [h_eq_hyp_4402] at matrix_linear_eq_of_mvpoly_poly_lem_12
    have ht : Tendsto γ (𝓝[Icc 0 l] val_fld_6330) (𝓝[π ⁻¹' C.Ω] (γ val_fld_6330)) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun θ hθ => show π (γ θ) ∈ C.Ω from
          (hγx θ hθ).symm ▸ (hxC θ hθ).1⟩
    obtain ⟨-, -, hu1, hbound⟩ := hconn.leaf O τ hτ
    refine ⟨fun t => u (τ t) b, ?_, ((hu1 b).differentiableOn one_ne_zero (η val_fld_6330) hO).differentiableAt
      (hτ.1.mem_nhds hO), ?_⟩
    · filter_upwards [ht.eventually matrix_linear_eq_of_mvpoly_poly_lem_12, self_mem_nhdsWithin] with θ e hθ
      rw [hp θ hθ] at e
      simp only [hh, e]
    · have := (hbound (η val_fld_6330) hO).2.2 b
      rwa [h_eq_hyp_4402, hγx val_fld_6330 hθ₀] at this
  have h_le_hyp_6070 : Differentiable ℝ η := hη.differentiable one_ne_zero
  have val_fld_128 : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have h_card_eq_hyp_50 : uIcc 0 l = Icc 0 l := uIcc_of_le hl.le
  have hcont : ContinuousOn h (Icc 0 l) := fun val_fld_6330 hθ₀ => by
    obtain ⟨φ, matrix_linear_eq_of_mvpoly_poly_lem_12, hφ, -⟩ := hloc val_fld_6330 hθ₀
    exact (hφ.continuousAt.comp h_le_hyp_6070.continuous.continuousAt).continuousWithinAt.congr_of_eventuallyEq
      matrix_linear_eq_of_mvpoly_poly_lem_12 (matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhdsWithin hθ₀)
  have hderiv : ∀ val_fld_6330 ∈ Ioo 0 l, HasDerivAt h (deriv h val_fld_6330) val_fld_6330 ∧
      |a (x val_fld_6330) (deriv η val_fld_6330) + deriv h val_fld_6330| ≤ √(μ (x val_fld_6330)) * ‖deriv η val_fld_6330‖ := by
    intro val_fld_6330 hθ₀
    obtain ⟨φ, matrix_linear_eq_of_mvpoly_poly_lem_12, hφ, hb⟩ := hloc val_fld_6330 (Ioo_subset_Icc_self hθ₀)
    have h_step_hyp_38134 : h =ᶠ[𝓝 val_fld_6330] φ ∘ η := by
      rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hθ₀.1 hθ₀.2)] at matrix_linear_eq_of_mvpoly_poly_lem_12
    have hd : HasDerivAt h (fderiv ℝ φ (η val_fld_6330) (deriv η val_fld_6330)) val_fld_6330 :=
      (hφ.hasFDerivAt.comp_hasDerivAt val_fld_6330 (h_le_hyp_6070 val_fld_6330).hasDerivAt).congr_of_eventuallyEq h_step_hyp_38134
    rw [hd.deriv]
    refine ⟨hd, ?_⟩
    have hn : ‖a (x val_fld_6330) + fderiv ℝ φ (η val_fld_6330)‖ ≤ √(μ (x val_fld_6330)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hb
    calc |a (x val_fld_6330) (deriv η val_fld_6330) + fderiv ℝ φ (η val_fld_6330) (deriv η val_fld_6330)|
        = ‖(a (x val_fld_6330) + fderiv ℝ φ (η val_fld_6330)) (deriv η val_fld_6330)‖ := by
          rw [Real.norm_eq_abs, add_apply]
      _ ≤ ‖a (x val_fld_6330) + fderiv ℝ φ (η val_fld_6330)‖ * ‖deriv η val_fld_6330‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ √(μ (x val_fld_6330)) * ‖deriv η val_fld_6330‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  have hmaps : MapsTo x (Icc 0 l) C.Ω := fun θ hθ => (hxC θ hθ).1
  have h_step_hyp_34548 : ContinuousOn (fun θ => a (x θ) (deriv η θ)) (Icc 0 l) :=
    (ha.comp hx hmaps).clm_apply val_fld_128.continuousOn
  have hBc : ContinuousOn (fun θ => √(μ (x θ)) * ‖deriv η θ‖) (Icc 0 l) :=
    (hμ.comp hx hmaps).sqrt.mul (continuous_norm.comp val_fld_128).continuousOn
  have hA : IntervalIntegrable (fun θ => a (x θ) (deriv η θ)) volume 0 l :=
    (h_card_eq_hyp_50 ▸ h_step_hyp_34548).intervalIntegrable
  have hB : IntervalIntegrable (fun θ => √(μ (x θ)) * ‖deriv η θ‖) volume 0 l :=
    (h_card_eq_hyp_50 ▸ hBc).intervalIntegrable
  obtain ⟨IsMatrixLinearSubsetPred4, h_mem_hyp_444⟩ := isCompact_Icc.exists_bound_of_continuousOn h_step_hyp_34548
  obtain ⟨ConvexMeasureNs1604, val_fld_5832⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  have hD : IntervalIntegrable (deriv h) volume 0 l := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2
      (IntegrableOn.of_bound measure_Ioo_lt_top (stronglyMeasurable_deriv h).aestronglyMeasurable
        (ConvexMeasureNs1604 + IsMatrixLinearSubsetPred4) (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ => ?_))
    have e1 := (hderiv θ hθ).2
    have e2 := h_mem_hyp_444 θ (Ioo_subset_Icc_self hθ)
    have matrix_linear_eq_lem_9940 := val_fld_5832 θ (Ioo_subset_Icc_self hθ)
    rw [Real.norm_eq_abs] at e2 matrix_linear_eq_lem_9940 ⊢
    have matrix_linear_eq_lem_662 := le_abs_self (√(μ (x θ)) * ‖deriv η θ‖)
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have h_finite_hyp_158 : ∫ θ in (0 : ℝ)..l, deriv h θ = h l - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le hcont
      (fun θ hθ => (hderiv θ hθ).1) hD
  have hsum : (∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m =
      ∫ θ in (0 : ℝ)..l, (a (x θ) (deriv η θ) + deriv h θ) := by
    rw [intervalIntegral.integral_add hA hD, h_finite_hyp_158, IsTensorLiouvillePropPred10, sub_eq_add_neg]
  rw [hsum]
  refine (intervalIntegral.abs_integral_le_integral_abs hl.le).trans ?_
  exact intervalIntegral.integral_mono_on_of_le_Ioo hl.le (hA.add hD).abs hB
    fun θ hθ => (hderiv θ hθ).2

end Arithmetic2.MilnorWood.Order
