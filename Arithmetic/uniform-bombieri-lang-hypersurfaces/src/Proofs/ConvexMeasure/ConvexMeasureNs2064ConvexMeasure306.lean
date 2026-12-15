import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs102ConvexMeasureSupp
import Proofs.ConvexMeasure.ConvexMeasureNs1878ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1000MeasurableEq128

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs2064

open ConvexMeasureNs1000

variable {n : ℕ}

theorem convex_measure_prop_lem_306 (hW : IsNormSumIntegralEqZeroPred) {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω)
    {φ₀ φ ψ : Space2 n → ℝ} (h_step_hyp_53194 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ derivDef_60 φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (h_le_hyp_790 : ∀ y ∈ Ω, ∀ v, derivDef_60 φ₀ y v + 2 * matrixNormSumDef (fun j => derivDef_8 (fun z => (ψ z : ℂ)) y (convexMeasureDef_898 j)) * matrixNormSumDef v ≤
      derivDef_60 φ y v)
    (η : ℕ → Space2 n → ℝ) (b : ℝ) (hη : ∀ k, IsSuppSubsetPred4 Ω fun z => (η k z : ℂ))
    (h_mem_hyp_1806 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (h_deg_mem_hyp_2 : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (α : Space2 n → Space2 n) (t : Space2 n → ℂ)
    (hα : AEStronglyMeasurable α (volume.restrict Ω)) (ht : AEStronglyMeasurable t (volume.restrict Ω))
    (h_step_hyp_9590 : mass_2 Ω (fun y => matrixNormSumDef (α y)) (φ - ψ) < ⊤) (h_step_hyp_16722 : mass_2 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) < ⊤)
    (hT : ∀ θ, IsSuppSubsetPred4 Ω θ → ∫ y in Ω, (∑ j, α y j * derivDef_8 θ y (convexMeasureDef_898 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, IsSuppSubsetPred4 Ω θ → ∀ j k, ∫ y in Ω, (α y k * derivDef_32 θ y (convexMeasureDef_898 j) - α y j * derivDef_32 θ y (convexMeasureDef_898 k)) = 0) :
    ∫⁻ y in Ω, ENNReal.ofReal (derivDef_60 φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * mass_2 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ)  := by
  classical
  have h_measurable_hyp_74 : MeasurableSet Ω := h_step_hyp_61992.measurableSet
  have h_step_hyp_56530 : ∀ k, ContDiff ℝ ∞ (η k) := fun k => by
    have h2 : (η k) = fun z => ((η k z : ℂ)).re := by ext; simp
    rw [h2]; exact reCLM.contDiff.comp (hη k).1
  have h_diff_hyp_6 : ∀ k y, DifferentiableAt ℝ (η k) y := fun k y => (h_step_hyp_56530 k).differentiable (by simp) y
  set val_fld_6522 : ℕ → Space2 n → Fin n → ℂ := fun k y j => derivDef_8 (fun z => (η k z : ℂ)) y (convexMeasureDef_898 j) with h_norm_le_hyp_158
  set h_step_hyp_12138 : ℕ → Space2 n → Fin n → ℂ := fun k y j => derivDef_32 (fun z => (η k z : ℂ)) y (convexMeasureDef_898 j) with h_step_hyp_55330
  set h_step_hyp_8834 : ℕ → Space2 n → Space2 n := fun k y => (η k y : ℂ) • α y with h_ne_hyp_12
  set idealDef_134 : ℕ → Space2 n → ℂ := fun k y => η k y * t y - Real.exp (-ψ y) * ∑ j, α y j * val_fld_6522 k y j with abs_exists_of_submodule_lem_2
  set h_step_hyp_58020 : ℕ → Fin n → Fin n → Space2 n → ℂ := fun k j l y => α y l * h_step_hyp_12138 k y j - α y j * h_step_hyp_12138 k y l
    with h_le_hyp_5806
  have hFc : ∀ k, Continuous (fun y => fderiv ℝ (fun z => (η k z : ℂ)) y) := fun k =>
    (hη k).1.continuous_fderiv (by simp)
  have h_cont_hyp_86 : ∀ k j, Continuous fun y => val_fld_6522 k y j := fun k j => by
    have := hFc k; simp only [h_norm_le_hyp_158, derivDef_8]; fun_prop
  have h_cont_hyp_34 : ∀ k j, Continuous fun y => h_step_hyp_12138 k y j := fun k j => by
    have := hFc k; simp only [h_step_hyp_55330, derivDef_32]; fun_prop
  have h_measurable_hyp_84 : AEStronglyMeasurable ψ (volume.restrict Ω) := hψ.continuousOn.aestronglyMeasurable h_measurable_hyp_74
  have h_measurable_hyp_72 : AEStronglyMeasurable φ (volume.restrict Ω) := hφ.continuousOn.aestronglyMeasurable h_measurable_hyp_74
  have h_measurable_hyp_12 : ∀ j, AEStronglyMeasurable (fun y => α y j) (volume.restrict Ω) := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have ev : ∀ y ∈ Ω, ∀ᶠ k in atTop, η k y = 1 ∧ fderiv ℝ (fun z => (η k z : ℂ)) y = 0 := by
    intro y hy
    obtain ⟨k₀, hk₀⟩ := (h_deg_mem_hyp_2 y hy).2
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hloc : (fun z => (η k z : ℂ)) =ᶠ[𝓝 y] fun _ => (1 : ℂ) := hk₀.mono fun z hz => by simp [hz k hk]
    exact ⟨hk₀.self_of_nhds k hk, by rw [hloc.fderiv_eq]; simp⟩
  set B := max b 0 with h_step_hyp_21066
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ y ∈ Ω, ∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ B * Real.exp (ψ y) := fun y hy k =>
    ((h_deg_mem_hyp_2 y hy).1 k).trans (by gcongr; exact le_max_left _ _)
  have h_exp_norm_le_hyp_2 : ∀ y ∈ Ω, ∀ k j, ‖val_fld_6522 k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := deriv_norm_le_of_diff_lem_12 (h_diff_hyp_6 k y) (convexMeasureDef_898 j)
    have ha := exp_norm_le_lem_98 j
    calc ‖val_fld_6522 k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have h_exp_norm_le_hyp_4 : ∀ y ∈ Ω, ∀ k j, ‖h_step_hyp_12138 k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := deriv_norm_le_of_diff_lem_8 (h_diff_hyp_6 k y) (convexMeasureDef_898 j)
    have ha := exp_norm_le_lem_98 j
    calc ‖h_step_hyp_12138 k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have h_integral_hyp_16 : ∫⁻ y in Ω, ENNReal.ofReal (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y))) ≠ ⊤ := by
    simpa [mass_2] using h_step_hyp_9590.ne
  have h_step_hyp_13052 : mass_2 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) =
      ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) := by
    simp only [mass_2, Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  have h_integral_hyp_24 : ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≠ ⊤ := by
    rw [← h_step_hyp_13052]; exact h_step_hyp_16722.ne
  have h_measurable_hyp_30 : AEMeasurable (fun y => ENNReal.ofReal (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y))))
      (volume.restrict Ω) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
    refine AEStronglyMeasurable.mul ?_ (Real.continuous_exp.comp_aestronglyMeasurable (h_measurable_hyp_72.sub h_measurable_hyp_84).neg)
    unfold matrixNormSumDef
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h_measurable_hyp_12 j).norm.pow 2
  have h_exp_le_hyp_80 : ∀ y, Real.exp (-ψ y) ^ 2 * Real.exp (ψ y) * Real.exp (-(φ y - 2 * ψ y)) =
      Real.exp (-(φ y - ψ y)) := fun y => by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have h_exp_le_hyp_34 : ∀ y, Real.exp (ψ y) * Real.exp (-φ y) = Real.exp (-(φ y - ψ y)) := fun y => by
    rw [← Real.exp_add]; ring_nf
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem : ∀ k, ∀ y ∈ Ω, ‖idealDef_134 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
      2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k y hy
    have h_le_hyp_6070 := h_mem_hyp_1806 k y
    have hs : ‖∑ j, α y j * val_fld_6522 k y j‖ ^ 2 ≤ matrixNormSumDef (α y) * (n * (B * Real.exp (ψ y))) := by
      refine (norm_sum_le_lem_42 _ _).trans ?_
      gcongr
      · unfold matrixNormSumDef; positivity
      · unfold matrixNormSumDef
        calc ∑ j, ‖val_fld_6522 k y j‖ ^ 2 ≤ ∑ _j : Fin n, B * Real.exp (ψ y) :=
              Finset.sum_le_sum fun j _ => h_exp_norm_le_hyp_2 y hy k j
          _ = _ := by simp
    have core_arithmetic_eq_lem_1284 : ‖(η k y : ℂ) * t y‖ ^ 2 ≤ ‖t y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h_le_hyp_6070.1]
      have : η k y * ‖t y‖ ≤ ‖t y‖ := mul_le_of_le_one_left (norm_nonneg _) h_le_hyp_6070.2
      exact pow_le_pow_left₀ (mul_nonneg h_le_hyp_6070.1 (norm_nonneg _)) this 2
    have h2 : ‖(Real.exp (-ψ y) : ℂ) * ∑ j, α y j * val_fld_6522 k y j‖ ^ 2 =
        Real.exp (-ψ y) ^ 2 * ‖∑ j, α y j * val_fld_6522 k y j‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; ring
    have h_eq_hyp_6764 : ‖idealDef_134 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
        2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y))) := by
      have hsub := norm_le_lem_706 ((η k y : ℂ) * t y) ((Real.exp (-ψ y) : ℂ) * ∑ j, α y j * val_fld_6522 k y j)
      rw [h2] at hsub
      have he := Real.exp_pos (-(φ y - 2 * ψ y))
      have matrix_linear_eq_lem_6442 := Real.exp_pos (-ψ y)
      rw [← h_exp_le_hyp_80 y]
      have h_step_hyp_41780 : 0 ≤ matrixNormSumDef (α y) := by unfold matrixNormSumDef; positivity
      have key : ‖idealDef_134 k y‖ ^ 2 ≤ 2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (matrixNormSumDef (α y) * (n * (B * Real.exp (ψ y))))) := by
        refine hsub.trans ?_
        gcongr
      calc ‖idealDef_134 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤ (2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (matrixNormSumDef (α y) * (n * (B * Real.exp (ψ y)))))) *
            Real.exp (-(φ y - 2 * ψ y)) := by gcongr
        _ = _ := by ring
    exact h_eq_hyp_6764
  have h_exp_norm_mem_hyp : ∀ k j l, ∀ y ∈ Ω, ‖h_step_hyp_58020 k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k j l y hy
    have hsub := norm_le_lem_706 (α y l * h_step_hyp_12138 k y j) (α y j * h_step_hyp_12138 k y l)
    simp only [norm_mul, mul_pow] at hsub
    have h1 := norm_le_lem_1186 (α y) l
    have h2 := norm_le_lem_1186 (α y) j
    have h3 := h_exp_norm_le_hyp_4 y hy k j
    have h4 := h_exp_norm_le_hyp_4 y hy k l
    have h_eq_hyp_6764 : ‖h_step_hyp_58020 k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y))) := by
      rw [← h_exp_le_hyp_34 y]
      have he := Real.exp_pos (-φ y)
      have key : ‖h_step_hyp_58020 k j l y‖ ^ 2 ≤ 4 * B * (matrixNormSumDef (α y) * Real.exp (ψ y)) := by
        refine hsub.trans ?_
        have h_step_hyp_41780 : 0 ≤ matrixNormSumDef (α y) := by unfold matrixNormSumDef; positivity
        have hBe : 0 ≤ B * Real.exp (ψ y) := by positivity
        nlinarith [mul_le_mul h1 h3 (by positivity) h_step_hyp_41780, mul_le_mul h2 h4 (by positivity) h_step_hyp_41780]
      calc _ ≤ 4 * B * (matrixNormSumDef (α y) * Real.exp (ψ y)) * Real.exp (-φ y) := by gcongr
        _ = _ := by ring
    exact h_eq_hyp_6764
  have h_measurable_hyp_54 : ∀ k, AEStronglyMeasurable (idealDef_134 k) (volume.restrict Ω) := by
    intro k
    have h1 : AEStronglyMeasurable (fun y => (η k y : ℂ) * t y) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp (h_step_hyp_56530 k).continuous).aestronglyMeasurable.mul ht
    have h2 : AEStronglyMeasurable (fun y => (Real.exp (-ψ y) : ℂ) * ∑ j, α y j * val_fld_6522 k y j)
        (volume.restrict Ω) := by
      refine (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_exp.comp_aestronglyMeasurable h_measurable_hyp_84.neg)).mul ?_
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h_measurable_hyp_12 j).mul (h_cont_hyp_86 k j).aestronglyMeasurable
    exact h1.sub h2
  have hbt : ∀ k, ∀ y ∈ Ω, ENNReal.ofReal (‖idealDef_134 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k y hy
    have h_eq_hyp_6764 := log_height_finrank_eq_zero_of_mvpoly_poly_lem k y hy
    calc ENNReal.ofReal (‖idealDef_134 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ ENNReal.ofReal
          (2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
            2 * (n * B) * (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal h_eq_hyp_6764
      _ = _ := by
        have h_step_hyp_41780 : 0 ≤ matrixNormSumDef (α y) := by unfold matrixNormSumDef; positivity
        have hnB : 0 ≤ (n : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
        have hX : 0 ≤ ‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) := by positivity
        have hY : 0 ≤ matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y)) := by positivity
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg zero_le_two hnB) hY),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (mul_nonneg zero_le_two hnB),
          ENNReal.ofReal_mul zero_le_two]
        simp
  have h_le_hyp_1668 : ∫⁻ y in Ω, (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    have hm1 : AEMeasurable (fun y => ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
        (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable
        ((ht.norm.pow 2).mul (Real.continuous_exp.comp_aestronglyMeasurable
          (h_measurable_hyp_72.sub (h_measurable_hyp_84.const_mul 2)).neg)))
    rw [lintegral_add_left' (hm1.const_mul _),
      lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) h_integral_hyp_24,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h_integral_hyp_16⟩
  have hbg : ∀ k j l, ∀ y ∈ Ω, ENNReal.ofReal (‖h_step_hyp_58020 k j l y‖ ^ 2 * Real.exp (-φ y)) ≤ (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k j l y hy
    have h_eq_hyp_6764 := h_exp_norm_mem_hyp k j l y hy
    calc ENNReal.ofReal (‖h_step_hyp_58020 k j l y‖ ^ 2 * Real.exp (-φ y)) ≤
          ENNReal.ofReal (4 * B * (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal h_eq_hyp_6764
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp
  have h_le_hyp_724 : ∫⁻ y in Ω, (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h_integral_hyp_16
  have h_measurable_hyp_118 : ∀ k, AEStronglyMeasurable (h_step_hyp_8834 k) (volume.restrict Ω) := fun k =>
    ((Complex.continuous_ofReal.comp (h_step_hyp_56530 k).continuous).aestronglyMeasurable).smul hα
  have h_measurable_hyp_42 : ∀ k j l, AEStronglyMeasurable (h_step_hyp_58020 k j l) (volume.restrict Ω) := fun k j l =>
    ((h_measurable_hyp_12 l).mul (h_cont_hyp_34 k j).aestronglyMeasurable).sub ((h_measurable_hyp_12 j).mul (h_cont_hyp_34 k l).aestronglyMeasurable)
  have h_mem_hyp_1406 : ∀ k y, y ∉ tsupport (fun z => (η k z : ℂ)) →
      h_step_hyp_8834 k y = 0 ∧ idealDef_134 k y = 0 ∧ ∀ j l, h_step_hyp_58020 k j l y = 0 := by
    intro k y hy
    have h2 := deriv_eq_zero_of_supp_lem hy
    have h1 : η k y = 0 := by simpa using image_eq_zero_of_notMem_tsupport hy
    exact ⟨by simp [h_ne_hyp_12, h1], by simp [abs_exists_of_submodule_lem_2, h_norm_le_hyp_158, derivDef_8, h1, h2], fun j l => by simp [h_le_hyp_5806, h_step_hyp_55330, derivDef_32, h2]⟩
  have h_step_hyp_8086 : ∀ {E : Type} [NormedAddCommGroup E] (f : Space2 n → E),
      AEStronglyMeasurable f (volume.restrict Ω) → (∀ y ∉ Ω, f y = 0) → AEStronglyMeasurable f volume := by
    intro E _ f hf h0
    have : Ω.indicator f = f := indicator_eq_self.2 fun y hy => by
      by_contra h; exact hy (h0 y h)
    rw [← this]; exact (aestronglyMeasurable_indicator_iff h_measurable_hyp_74).2 hf
  have hfin : ∀ (k : ℕ) (f w : Space2 n → ℝ) (G : Space2 n → ENNReal), ContinuousOn w Ω →
      (∀ y ∉ tsupport (fun z => (η k z : ℂ)), f y = 0) → (∀ y, 0 ≤ f y) →
      (∀ y ∈ Ω, ENNReal.ofReal (f y * Real.exp (-w y)) ≤ G y) → ∫⁻ y in Ω, G y ≠ ⊤ →
      ∫⁻ y, ENNReal.ofReal (f y) < ⊤ := by
    intro k f w G hw core_arithmetic_eq_zero_lem_46 h_le_hyp_14 hfG hG
    have hC : IsCompact (tsupport (fun z => (η k z : ℂ))) := (hη k).2.1
    have h_subset_hyp_54 := (hη k).2.2
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn ((Real.continuous_exp.comp_continuousOn hw).mono h_subset_hyp_54)
    have hsub : (fun y => ENNReal.ofReal (f y)).support ⊆ Ω := fun y hy => by
      by_contra h
      exact hy (by simp [core_arithmetic_eq_zero_lem_46 y fun h' => h (h_subset_hyp_54 h')])
    rw [← setLIntegral_eq_of_support_subset hsub]
    calc ∫⁻ y in Ω, ENNReal.ofReal (f y) ≤ ∫⁻ y in Ω, G y * ENNReal.ofReal (max M 0) := by
          refine setLIntegral_mono' h_measurable_hyp_74 fun y hy => ?_
          by_cases h_step_hyp_36306 : y ∈ tsupport (fun z => (η k z : ℂ))
          · have h1 : Real.exp (w y) ≤ max M 0 := by
              have := hM y h_step_hyp_36306
              simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
              exact this.trans (le_max_left _ _)
            have h2 : f y = f y * Real.exp (-w y) * Real.exp (w y) := by
              rw [mul_assoc, ← Real.exp_add]; simp
            have h3 : f y ≤ f y * Real.exp (-w y) * max M 0 := by
              calc f y = f y * Real.exp (-w y) * Real.exp (w y) := h2
                _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (h_le_hyp_14 y) (Real.exp_pos _).le)
            calc ENNReal.ofReal (f y) ≤ ENNReal.ofReal (f y * Real.exp (-w y) * max M 0) :=
                  ENNReal.ofReal_le_ofReal h3
              _ = ENNReal.ofReal (f y * Real.exp (-w y)) * ENNReal.ofReal (max M 0) :=
                  ENNReal.ofReal_mul' (le_max_right _ _)
              _ ≤ _ := mul_le_mul_left (hfG y hy) _
          · simp [core_arithmetic_eq_zero_lem_46 y h_step_hyp_36306]
      _ = (∫⁻ y in Ω, G y) * ENNReal.ofReal (max M 0) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top hG.lt_top ENNReal.ofReal_lt_top
  have h_integral_hyp_26 : ∀ j, ∫⁻ y in Ω, ENNReal.ofReal (‖α y j‖ ^ 2 * Real.exp (-(φ y - ψ y))) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top h_integral_hyp_16 (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (norm_le_lem_1186 _ _) (Real.exp_pos _).le))
  have h_cont_hyp_82 : ContinuousOn (fun y => (Real.exp (-(φ y - ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub hψ.continuousOn).neg)
  have h_cont_hyp_114 : ContinuousOn (fun y => (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)).neg)
  have h_step_hyp_28 : ∀ k y, matrixNormSumDef (h_step_hyp_8834 k y) ≤ matrixNormSumDef (α y) := by
    intro k y
    unfold matrixNormSumDef
    refine Finset.sum_le_sum fun i _ => ?_
    have := h_mem_hyp_1806 k y
    simp only [h_ne_hyp_12, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [this.1, this.2])
  have step : ∀ k, ∫⁻ y in Ω, ENNReal.ofReal (derivDef_60 φ₀ y (h_step_hyp_8834 k y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y in Ω, ENNReal.ofReal (‖idealDef_134 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖h_step_hyp_58020 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
    intro k
    set LinearRecurrenceNs138 := tsupport (fun z => (η k z : ℂ)) with hCs
    have hC : IsCompact LinearRecurrenceNs138 := (hη k).2.1
    have h_subset_hyp_54 : LinearRecurrenceNs138 ⊆ Ω := (hη k).2.2
    obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ z in 𝓝ˢ LinearRecurrenceNs138, η K z = 1 := by
      obtain ⟨K, hK⟩ := hC.elim_directed_cover (fun K => interior {z | ∀ k' ≥ K, η k' z = 1})
        (fun _ => isOpen_interior) (fun y hy => by
          obtain ⟨k₀, hk₀⟩ := (h_deg_mem_hyp_2 y (h_subset_hyp_54 hy)).2
          exact mem_iUnion.2 ⟨k₀, mem_interior_iff_mem_nhds.2 hk₀⟩)
        (Monotone.directed_le fun K K' hKK' => interior_mono fun z hz k' hk' => hz k' (hKK'.trans hk'))
      exact ⟨K, Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK)
        fun z hz => interior_subset hz K le_rfl⟩
    have hoff : ∀ y ∉ Ω, y ∉ LinearRecurrenceNs138 := fun y hy h => hy (h_subset_hyp_54 h)
    have h_mem_hyp_2734 : ∀ θ, IsSuppSubsetPred4 Ω θ → ∫ y, (∑ j, h_step_hyp_8834 k y j * derivDef_8 θ y (convexMeasureDef_898 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∫ y, idealDef_134 k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
      intro θ hθ
      set θ' : Space2 n → ℂ := fun z => (η k z : ℂ) * θ z with h_step_hyp_27092
      have h_step_hyp_7744 : IsSuppSubsetPred4 Ω θ' := ConvexMeasureNs102.convex_measure_eq_lem_7600 h_step_hyp_61992 (hη k).1.contDiffOn hθ
      have h_eq_hyp_7786 : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have h_diff_hyp_20 : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have h_step_hyp_28732 : ∀ y v, derivDef_8 θ' y v = η k y * derivDef_8 θ y v + θ y * derivDef_8 (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (h_diff_hyp_20 y) (h_eq_hyp_7786 y)
        simp only [derivDef_8, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have E : ∀ y, (Real.exp (-ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          (Real.exp (-(φ y - ψ y)) : ℂ) := fun y => by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
      set ArtinGaloisNs1484 : Space2 n → ℂ := fun y => ∑ j, α y j * (θ y * val_fld_6522 k y j * (Real.exp (-(φ y - ψ y)) : ℂ))
        with hBf
      have hsum : ∀ y (c : ℂ), ∑ j, α y j * (θ y * val_fld_6522 k y j * c) = (∑ j, α y j * val_fld_6522 k y j) * (θ y * c) :=
        fun y c => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      have artin_galois_prop_lem_222 : ∀ y, (∑ j, h_step_hyp_8834 k y j * derivDef_8 θ y (convexMeasureDef_898 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
          (∑ j, α y j * derivDef_8 θ' y (convexMeasureDef_898 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - ArtinGaloisNs1484 y := by
        intro y
        have h1 : ∑ j, α y j * derivDef_8 θ' y (convexMeasureDef_898 j) =
            ∑ j, h_step_hyp_8834 k y j * derivDef_8 θ y (convexMeasureDef_898 j) + (∑ j, α y j * val_fld_6522 k y j) * θ y := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            simp only [h_step_hyp_28732, h_ne_hyp_12, h_norm_le_hyp_158, Pi.smul_apply, smul_eq_mul]; ring
        rw [h1]; simp only [hBf, hsum]; ring
      have matrix_linear_le_lem_1514 : ∀ y, idealDef_134 k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - ArtinGaloisNs1484 y := by
        intro y
        simp only [hBf, abs_exists_of_submodule_lem_2, h_step_hyp_27092, hsum, ← E y]
        ring
      have hcomp : ∀ f : Space2 n → ℂ, ContinuousOn f Ω → ∀ {c : Space2 n → ℂ} (hc : Continuous c),
          (∀ y ∉ tsupport θ, c y = 0) → ∀ j, Integrable (fun y => α y j * (c y * f y)) (volume.restrict Ω) :=
        fun f hf c hc hc0 j => integrable_eq_of_cont_measurable_lem h_measurable_hyp_74 hθ.2.1 hθ.2.2 (h_measurable_hyp_12 j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (h_integral_hyp_26 j)
          (hc.continuousOn.mul hf) (fun y hy => by simp [hc0 y hy])
      have hBi : Integrable ArtinGaloisNs1484 (volume.restrict Ω) := by
        refine integrable_finsetSum _ fun j _ => ?_
        have := hcomp _ h_cont_hyp_82 (c := fun y => θ y * val_fld_6522 k y j) ((hθ.1.continuous).mul (h_cont_hyp_86 k j))
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) j
        simpa [mul_assoc] using this
      have h_submodule_hyp_62 : Integrable (fun y => (∑ j, α y j * derivDef_8 θ' y (convexMeasureDef_898 j)) * (Real.exp (-(φ y - ψ y)) : ℂ))
          (volume.restrict Ω) := by
        simp only [Finset.sum_mul]
        refine integrable_finsetSum _ fun j _ => ?_
        have hc : Continuous fun y => derivDef_8 θ' y (convexMeasureDef_898 j) := by
          have := h_step_hyp_7744.1.continuous_fderiv (by simp); simp only [derivDef_8]; fun_prop
        have := integrable_eq_of_cont_measurable_lem h_measurable_hyp_74 h_step_hyp_7744.2.1 h_step_hyp_7744.2.2 (h_measurable_hyp_12 j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (h_integral_hyp_26 j)
          (hc.continuousOn.mul h_cont_hyp_82) (fun y hy => by simp [derivDef_8, deriv_eq_zero_of_supp_lem hy])
        simpa [mul_assoc] using this
      have hTi : Integrable (fun y => t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) (volume.restrict Ω) := by
        have := integrable_eq_of_cont_measurable_lem h_measurable_hyp_74 h_step_hyp_7744.2.1 h_step_hyp_7744.2.2 ht
          (w := fun y => φ y - 2 * ψ y) (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)) h_integral_hyp_24
          (h_step_hyp_7744.1.continuous.continuousOn.mul h_cont_hyp_114) (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        simpa [mul_assoc] using this
      calc ∫ y, (∑ j, h_step_hyp_8834 k y j * derivDef_8 θ y (convexMeasureDef_898 j)) * (Real.exp (-(φ y - ψ y)) : ℂ)
          = ∫ y in Ω, (∑ j, h_step_hyp_8834 k y j * derivDef_8 θ y (convexMeasureDef_898 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(h_mem_hyp_1406 k y (hoff y hy)).1]).symm
        _ = ∫ y in Ω, ((∑ j, α y j * derivDef_8 θ' y (convexMeasureDef_898 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - ArtinGaloisNs1484 y) := by
            simp_rw [artin_galois_prop_lem_222]
        _ = ∫ y in Ω, (t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - ArtinGaloisNs1484 y) := by
            rw [integral_sub h_submodule_hyp_62 hBi, integral_sub hTi hBi, hT θ' h_step_hyp_7744]
        _ = ∫ y in Ω, idealDef_134 k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by simp_rw [matrix_linear_le_lem_1514]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(h_mem_hyp_1406 k y (hoff y hy)).2.1]
    have h_mem_hyp_4330 : ∀ θ, IsSuppSubsetPred4 Ω θ → ∀ j l, ∫ y, h_step_hyp_58020 k j l y * θ y =
        -∫ y, (h_step_hyp_8834 k y l * derivDef_32 θ y (convexMeasureDef_898 j) - h_step_hyp_8834 k y j * derivDef_32 θ y (convexMeasureDef_898 l)) := by
      intro θ hθ j l
      set θ' : Space2 n → ℂ := fun z => (η k z : ℂ) * θ z with h_step_hyp_27092
      have h_step_hyp_7744 : IsSuppSubsetPred4 Ω θ' := ConvexMeasureNs102.convex_measure_eq_lem_7600 h_step_hyp_61992 (hη k).1.contDiffOn hθ
      have h_eq_hyp_7786 : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have h_diff_hyp_20 : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have hdb : ∀ y v, derivDef_32 θ' y v = η k y * derivDef_32 θ y v + θ y * derivDef_32 (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (h_diff_hyp_20 y) (h_eq_hyp_7786 y)
        simp only [derivDef_32, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have tensorPower : ∀ y, α y l * derivDef_32 θ' y (convexMeasureDef_898 j) - α y j * derivDef_32 θ' y (convexMeasureDef_898 l) =
          (h_step_hyp_8834 k y l * derivDef_32 θ y (convexMeasureDef_898 j) - h_step_hyp_8834 k y j * derivDef_32 θ y (convexMeasureDef_898 l)) + h_step_hyp_58020 k j l y * θ y := by
        intro y; simp only [hdb, h_ne_hyp_12, h_le_hyp_5806, h_step_hyp_55330, Pi.smul_apply, smul_eq_mul]; ring
      have h_cont_hyp_222 : ∀ i, Continuous fun y => derivDef_32 θ y (convexMeasureDef_898 i) := fun i => by
        have := hθ.1.continuous_fderiv (by simp); simp only [derivDef_32]; fun_prop
      have h_step_hyp_33820 : Continuous fun y => (η k y : ℂ) := Complex.continuous_ofReal.comp (h_step_hyp_56530 k).continuous
      have hP1 : ∀ a b, Integrable (fun y => h_step_hyp_8834 k y a * derivDef_32 θ y (convexMeasureDef_898 b)) (volume.restrict Ω) := by
        intro a b
        have := integrable_eq_of_cont_measurable_lem h_measurable_hyp_74 hθ.2.1 hθ.2.2 (h_measurable_hyp_12 a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (h_integral_hyp_26 a) ((h_step_hyp_33820.mul (h_cont_hyp_222 b)).continuousOn)
          (fun y hy => by simp [derivDef_32, deriv_eq_zero_of_supp_lem hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * ((η k y : ℂ) * derivDef_32 θ y (convexMeasureDef_898 b)) = ((η k y : ℂ) • α y) a * derivDef_32 θ y (convexMeasureDef_898 b)
        rw [Pi.smul_apply, smul_eq_mul]; ring
      have h_step_hyp_9322 : ∀ a b, Integrable (fun y => α y a * h_step_hyp_12138 k y b * θ y) (volume.restrict Ω) := by
        intro a b
        have := integrable_eq_of_cont_measurable_lem h_measurable_hyp_74 hθ.2.1 hθ.2.2 (h_measurable_hyp_12 a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (h_integral_hyp_26 a) (((h_cont_hyp_34 k b).mul hθ.1.continuous).continuousOn)
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * (h_step_hyp_12138 k y b * θ y) = α y a * h_step_hyp_12138 k y b * θ y
        ring
      have hPi : Integrable (fun y => h_step_hyp_8834 k y l * derivDef_32 θ y (convexMeasureDef_898 j) - h_step_hyp_8834 k y j * derivDef_32 θ y (convexMeasureDef_898 l))
          (volume.restrict Ω) := (hP1 l j).sub (hP1 j l)
      have hQi : Integrable (fun y => h_step_hyp_58020 k j l y * θ y) (volume.restrict Ω) :=
        ((h_step_hyp_9322 l j).sub (h_step_hyp_9322 j l)).congr (ae_of_all _ fun y => by
          show α y l * h_step_hyp_12138 k y j * θ y - α y j * h_step_hyp_12138 k y l * θ y = (α y l * h_step_hyp_12138 k y j - α y j * h_step_hyp_12138 k y l) * θ y
          ring)
      have h0 := hS θ' h_step_hyp_7744 j l
      simp_rw [tensorPower] at h0
      rw [integral_add hPi hQi] at h0
      have e1 : ∫ y in Ω, h_step_hyp_58020 k j l y * θ y = ∫ y, h_step_hyp_58020 k j l y * θ y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(h_mem_hyp_1406 k y (hoff y hy)).2.2 j l]
      have e2 : ∫ y in Ω, (h_step_hyp_8834 k y l * derivDef_32 θ y (convexMeasureDef_898 j) - h_step_hyp_8834 k y j * derivDef_32 θ y (convexMeasureDef_898 l)) =
          ∫ y, (h_step_hyp_8834 k y l * derivDef_32 θ y (convexMeasureDef_898 j) - h_step_hyp_8834 k y j * derivDef_32 θ y (convexMeasureDef_898 l)) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(h_mem_hyp_1406 k y (hoff y hy)).1]
      rw [← e1, ← e2]
      linear_combination h0
    have key := ConvexMeasureNs1878.convex_measure_prop_of_compact_lem hW h_step_hyp_61992 h_step_hyp_53194 hφ₀ hφ hψ h_le_hyp_790 hC h_subset_hyp_54 (hη K) hK (h_step_hyp_8834 k) (idealDef_134 k) (h_step_hyp_58020 k)
      (h_step_hyp_8086 _ (h_measurable_hyp_118 k) fun y hy => (h_mem_hyp_1406 k y (hoff y hy)).1)
      (h_step_hyp_8086 _ (h_measurable_hyp_54 k) fun y hy => (h_mem_hyp_1406 k y (hoff y hy)).2.1)
      (fun j l => h_step_hyp_8086 _ (h_measurable_hyp_42 k j l) fun y hy => (h_mem_hyp_1406 k y (hoff y hy)).2.2 j l)
      (fun y hy => (h_mem_hyp_1406 k y hy).1) (fun y hy => (h_mem_hyp_1406 k y hy).2.1) (fun y hy j l => (h_mem_hyp_1406 k y hy).2.2 j l)
      (hfin k (fun y => matrixNormSumDef (h_step_hyp_8834 k y)) (fun y => φ y - ψ y)
        (fun y => ENNReal.ofReal (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y))))
        (hφ.continuousOn.sub hψ.continuousOn) (fun y hy => by simp [(h_mem_hyp_1406 k y hy).1, matrixNormSumDef])
        (fun y => by unfold matrixNormSumDef; positivity)
        (fun y _ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h_step_hyp_28 k y) (Real.exp_pos _).le))
        h_integral_hyp_16)
      (hfin k (fun y => ‖idealDef_134 k y‖ ^ 2) (fun y => φ y - 2 * ψ y) _
        (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn))
        (fun y hy => by simp [(h_mem_hyp_1406 k y hy).2.1]) (fun y => by positivity) (hbt k) h_le_hyp_1668)
      (fun j l => hfin k (fun y => ‖h_step_hyp_58020 k j l y‖ ^ 2) φ _ hφ.continuousOn
        (fun y hy => by simp [(h_mem_hyp_1406 k y hy).2.2 j l]) (fun y => by positivity) (hbg k j l) h_le_hyp_724)
      h_mem_hyp_2734 h_mem_hyp_4330
    have toΩ : ∀ f : Space2 n → ENNReal, (∀ y ∉ LinearRecurrenceNs138, f y = 0) → ∫⁻ y, f y = ∫⁻ y in Ω, f y :=
      fun f hf => (setLIntegral_eq_of_support_subset fun y hy => by
        by_contra h; exact hy (hf y fun h' => h (h_subset_hyp_54 h'))).symm
    rw [toΩ _ (fun y hy => by simp [(h_mem_hyp_1406 k y hy).1, derivDef_60]),
      toΩ _ (fun y hy => by simp [(h_mem_hyp_1406 k y hy).2.1])] at key
    have h_integral_hyp_46 : ∀ j l, ∫⁻ y, ENNReal.ofReal (‖h_step_hyp_58020 k j l y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y in Ω, ENNReal.ofReal (‖h_step_hyp_58020 k j l y‖ ^ 2 * Real.exp (-φ y)) := fun j l =>
      toΩ _ (fun y hy => by simp [(h_mem_hyp_1406 k y hy).2.2 j l])
    simp only [h_integral_hyp_46] at key
    exact key
  have integral_le_of_cont_measurable_lem : ∫⁻ y in Ω, ENNReal.ofReal (derivDef_60 φ₀ y (α y) * Real.exp (-φ y)) ≤
      liminf (fun k => ∫⁻ y in Ω, ENNReal.ofReal (derivDef_60 φ₀ y (h_step_hyp_8834 k y) * Real.exp (-φ y))) atTop := by
    have hm : ∀ k, AEMeasurable (fun y => ENNReal.ofReal (derivDef_60 φ₀ y (h_step_hyp_8834 k y) * Real.exp (-φ y)))
        (volume.restrict Ω) := by
      intro k
      have h_measurable_hyp_118 : AEStronglyMeasurable (h_step_hyp_8834 k) (volume.restrict Ω) :=
        ((Complex.continuous_ofReal.comp (h_step_hyp_56530 k).continuous).aestronglyMeasurable).smul hα
      have := (measurable_eq_lem_128 h_step_hyp_61992 h_step_hyp_53194 h_measurable_hyp_118).mul (Real.continuous_exp.comp_aestronglyMeasurable h_measurable_hyp_72.neg)
      exact ENNReal.measurable_ofReal.comp_aemeasurable this.aemeasurable
    calc _ = ∫⁻ y in Ω, liminf (fun k => ENNReal.ofReal (derivDef_60 φ₀ y (h_step_hyp_8834 k y) * Real.exp (-φ y))) atTop := by
          refine lintegral_congr_ae (ae_restrict_of_forall_mem h_measurable_hyp_74 fun y hy => ?_)
          refine (Tendsto.liminf_eq ?_).symm
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ev y hy] with k hk
          simp [h_ne_hyp_12, hk.1]
      _ ≤ _ := lintegral_liminf_le' hm
  have h_tendsto_hyp_110 : Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖idealDef_134 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
      atTop (𝓝 (mass_2 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    rw [h_step_hyp_13052]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      exact ((h_measurable_hyp_54 k).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable (h_measurable_hyp_72.sub (h_measurable_hyp_84.const_mul 2)).neg)
    · intro k
      refine ae_restrict_of_forall_mem h_measurable_hyp_74 fun y hy => ?_
      exact hbt k y hy
    · exact h_le_hyp_1668
    · refine ae_restrict_of_forall_mem h_measurable_hyp_74 fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [abs_exists_of_submodule_lem_2, h_norm_le_hyp_158, derivDef_8, hk.1, hk.2]
  have h_tendsto_hyp_134 : ∀ j l, Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖h_step_hyp_58020 k j l y‖ ^ 2 * Real.exp (-φ y)))
      atTop (𝓝 0) := by
    intro j l
    have h0 : (0 : ENNReal) = ∫⁻ y in Ω, (0 : ENNReal) := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (matrixNormSumDef (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      refine ((AEStronglyMeasurable.sub ?_ ?_).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable h_measurable_hyp_72.neg)
      · exact (h_measurable_hyp_12 l).mul (h_cont_hyp_34 k j).aestronglyMeasurable
      · exact (h_measurable_hyp_12 j).mul (h_cont_hyp_34 k l).aestronglyMeasurable
    · intro k
      refine ae_restrict_of_forall_mem h_measurable_hyp_74 fun y hy => ?_
      exact hbg k j l y hy
    · exact h_le_hyp_724
    · refine ae_restrict_of_forall_mem h_measurable_hyp_74 fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [h_le_hyp_5806, h_step_hyp_55330, derivDef_32, hk.2]
  have lim : Tendsto (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖idealDef_134 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖h_step_hyp_58020 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop
      (𝓝 (2 * mass_2 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    have h1 := ENNReal.Tendsto.const_mul h_tendsto_hyp_110 (Or.inr (by norm_num : (2 : ENNReal) ≠ ⊤))
    have h2 : Tendsto (fun k => (∑ j, ∑ l, ∫⁻ y in Ω,
        ENNReal.ofReal (‖h_step_hyp_58020 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
        tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun l _ => h_tendsto_hyp_134 j l
      simp only [Finset.sum_const_zero] at this
      simp_rw [div_eq_mul_inv]
      simpa using ENNReal.Tendsto.mul_const this (Or.inr (by simp))
    simpa using h1.add h2
  calc _ ≤ _ := integral_le_of_cont_measurable_lem
    _ ≤ liminf (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖idealDef_134 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖h_step_hyp_58020 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop :=
      liminf_le_liminf (Eventually.of_forall step)
    _ = _ := lim.liminf_eq

end Arithmetic2.Hyperbolic.ConvexMeasureNs2064
