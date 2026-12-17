import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureIntegrableIntegral36
import Proofs.Measure.MeasurableMeasureIntegrable39
import Proofs.Measure.MeasurableMeasureIntegrable34

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace aux_sym_5167.AuxNs5459.MeasurableMeasureNs116

open MeasurableMeasureNs57

variable {n : ℕ}

theorem integral_ennreal_le_of_complex_lem (hW : integralComplexNormDef) {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω)
    {φ₀ φ ψ : AuxStruct22 n → ℝ} (h_step_47092 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ aux_sym_3547 φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (h_step_2902 : ∀ y ∈ Ω, ∀ v, aux_sym_3547 φ₀ y v + 2 * aux_sym_1914 (fun j => aux_sym_310 (fun z => (ψ z : ℂ)) y (aux_decl_1015 j)) * aux_sym_1914 v ≤
      aux_sym_3547 φ y v)
    (η : ℕ → AuxStruct22 n → ℝ) (b : ℝ) (hη : ∀ k, auxDef_8083 Ω fun z => (η k z : ℂ))
    (h_step_22696 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (h_step_13322 : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (α : AuxStruct22 n → AuxStruct22 n) (t : AuxStruct22 n → ℂ)
    (hα : AEStronglyMeasurable α (volume.restrict Ω)) (ht : AEStronglyMeasurable t (volume.restrict Ω))
    (h_step_8430 : aux_sym_127 Ω (fun y => aux_sym_1914 (α y)) (φ - ψ) < ⊤) (h_step_14728 : aux_sym_127 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) < ⊤)
    (hT : ∀ θ, auxDef_8083 Ω θ → ∫ y in Ω, (∑ j, α y j * aux_sym_310 θ y (aux_decl_1015 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, auxDef_8083 Ω θ → ∀ j k, ∫ y in Ω, (α y k * aux_sym_1609 θ y (aux_decl_1015 j) - α y j * aux_sym_1609 θ y (aux_decl_1015 k)) = 0) :
    ∫⁻ y in Ω, ENNReal.ofReal (aux_sym_3547 φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * aux_sym_127 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ)  := by
  classical
  have h_step_34121 : MeasurableSet Ω := h_step_54887.measurableSet
  have h_step_50033 : ∀ k, ContDiff ℝ ∞ (η k) := fun k => by
    have h2 : (η k) = fun z => ((η k z : ℂ)).re := by ext; simp
    rw [h2]; exact reCLM.contDiff.comp (hη k).1
  have h_step_2596 : ∀ k y, DifferentiableAt ℝ (η k) y := fun k y => (h_step_50033 k).differentiable (by simp) y
  set h_step_53960 : ℕ → AuxStruct22 n → Fin n → ℂ := fun k y j => aux_sym_310 (fun z => (η k z : ℂ)) y (aux_decl_1015 j) with h_step_51641
  set h_step_10700 : ℕ → AuxStruct22 n → Fin n → ℂ := fun k y j => aux_sym_1609 (fun z => (η k z : ℂ)) y (aux_decl_1015 j) with h_step_48989
  set h_step_7767 : ℕ → AuxStruct22 n → AuxStruct22 n := fun k y => (η k y : ℂ) • α y with h_step_1779
  set aux_sym_4982 : ℕ → AuxStruct22 n → ℂ := fun k y => η k y * t y - Real.exp (-ψ y) * ∑ j, α y j * h_step_53960 k y j with aux_sym_3163
  set h_step_51327 : ℕ → Fin n → Fin n → AuxStruct22 n → ℂ := fun k j l y => α y l * h_step_10700 k y j - α y j * h_step_10700 k y l
    with h_step_20840
  have hFc : ∀ k, Continuous (fun y => fderiv ℝ (fun z => (η k z : ℂ)) y) := fun k =>
    (hη k).1.continuous_fderiv (by simp)
  have h_step_16320 : ∀ k j, Continuous fun y => h_step_53960 k y j := fun k j => by
    have := hFc k; simp only [h_step_51641, aux_sym_310]; fun_prop
  have h_step_5769 : ∀ k j, Continuous fun y => h_step_10700 k y j := fun k j => by
    have := hFc k; simp only [h_step_48989, aux_sym_1609]; fun_prop
  have h_step_38366 : AEStronglyMeasurable ψ (volume.restrict Ω) := hψ.continuousOn.aestronglyMeasurable h_step_34121
  have h_step_32964 : AEStronglyMeasurable φ (volume.restrict Ω) := hφ.continuousOn.aestronglyMeasurable h_step_34121
  have h_step_5462 : ∀ j, AEStronglyMeasurable (fun y => α y j) (volume.restrict Ω) := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have ev : ∀ y ∈ Ω, ∀ᶠ k in atTop, η k y = 1 ∧ fderiv ℝ (fun z => (η k z : ℂ)) y = 0 := by
    intro y hy
    obtain ⟨k₀, hk₀⟩ := (h_step_13322 y hy).2
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hloc : (fun z => (η k z : ℂ)) =ᶠ[𝓝 y] fun _ => (1 : ℂ) := hk₀.mono fun z hz => by simp [hz k hk]
    exact ⟨hk₀.self_of_nhds k hk, by rw [hloc.fderiv_eq]; simp⟩
  set B := max b 0 with h_step_18648
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ y ∈ Ω, ∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ B * Real.exp (ψ y) := fun y hy k =>
    ((h_step_13322 y hy).1 k).trans (by gcongr; exact le_max_left _ _)
  have h_step_46318 : ∀ y ∈ Ω, ∀ k j, ‖h_step_53960 k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := complex_deriv_le_lem_12 (h_step_2596 k y) (aux_decl_1015 j)
    have ha := norm_le_lem_234 j
    calc ‖h_step_53960 k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have h_step_54002 : ∀ y ∈ Ω, ∀ k j, ‖h_step_10700 k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := complex_deriv_le_lem_11 (h_step_2596 k y) (aux_decl_1015 j)
    have ha := norm_le_lem_234 j
    calc ‖h_step_10700 k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have h_step_14822 : ∫⁻ y in Ω, ENNReal.ofReal (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y))) ≠ ⊤ := by
    simpa [aux_sym_127] using h_step_8430.ne
  have h_step_11508 : aux_sym_127 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) =
      ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) := by
    simp only [aux_sym_127, Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  have h_step_24455 : ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≠ ⊤ := by
    rw [← h_step_11508]; exact h_step_14728.ne
  have h_step_8700 : AEMeasurable (fun y => ENNReal.ofReal (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y))))
      (volume.restrict Ω) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
    refine AEStronglyMeasurable.mul ?_ (Real.continuous_exp.comp_aestronglyMeasurable (h_step_32964.sub h_step_38366).neg)
    unfold aux_sym_1914
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h_step_5462 j).norm.pow 2
  have h_step_34010 : ∀ y, Real.exp (-ψ y) ^ 2 * Real.exp (ψ y) * Real.exp (-(φ y - 2 * ψ y)) =
      Real.exp (-(φ y - ψ y)) := fun y => by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have h_step_19585 : ∀ y, Real.exp (ψ y) * Real.exp (-φ y) = Real.exp (-(φ y - ψ y)) := fun y => by
    rw [← Real.exp_add]; ring_nf
  have aux_sym_1417 : ∀ k, ∀ y ∈ Ω, ‖aux_sym_4982 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
      2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k y hy
    have h_step_21851 := h_step_22696 k y
    have hs : ‖∑ j, α y j * h_step_53960 k y j‖ ^ 2 ≤ aux_sym_1914 (α y) * (n * (B * Real.exp (ψ y))) := by
      refine (norm_sum_le_lem_9 _ _).trans ?_
      gcongr
      · unfold aux_sym_1914; positivity
      · unfold aux_sym_1914
        calc ∑ j, ‖h_step_53960 k y j‖ ^ 2 ≤ ∑ _j : Fin n, B * Real.exp (ψ y) :=
              Finset.sum_le_sum fun j _ => h_step_46318 y hy k j
          _ = _ := by simp
    have aux_sym_799 : ‖(η k y : ℂ) * t y‖ ^ 2 ≤ ‖t y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h_step_21851.1]
      have : η k y * ‖t y‖ ≤ ‖t y‖ := mul_le_of_le_one_left (norm_nonneg _) h_step_21851.2
      exact pow_le_pow_left₀ (mul_nonneg h_step_21851.1 (norm_nonneg _)) this 2
    have h2 : ‖(Real.exp (-ψ y) : ℂ) * ∑ j, α y j * h_step_53960 k y j‖ ^ 2 =
        Real.exp (-ψ y) ^ 2 * ‖∑ j, α y j * h_step_53960 k y j‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; ring
    have h_step_38824 : ‖aux_sym_4982 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
        2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y))) := by
      have hsub := norm_le_of_complex_lem_120 ((η k y : ℂ) * t y) ((Real.exp (-ψ y) : ℂ) * ∑ j, α y j * h_step_53960 k y j)
      rw [h2] at hsub
      have he := Real.exp_pos (-(φ y - 2 * ψ y))
      have aux_sym_5187 := Real.exp_pos (-ψ y)
      rw [← h_step_34010 y]
      have h_step_36865 : 0 ≤ aux_sym_1914 (α y) := by unfold aux_sym_1914; positivity
      have key : ‖aux_sym_4982 k y‖ ^ 2 ≤ 2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (aux_sym_1914 (α y) * (n * (B * Real.exp (ψ y))))) := by
        refine hsub.trans ?_
        gcongr
      calc ‖aux_sym_4982 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤ (2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (aux_sym_1914 (α y) * (n * (B * Real.exp (ψ y)))))) *
            Real.exp (-(φ y - 2 * ψ y)) := by gcongr
        _ = _ := by ring
    exact h_step_38824
  have h_step_31436 : ∀ k j l, ∀ y ∈ Ω, ‖h_step_51327 k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k j l y hy
    have hsub := norm_le_of_complex_lem_120 (α y l * h_step_10700 k y j) (α y j * h_step_10700 k y l)
    simp only [norm_mul, mul_pow] at hsub
    have h1 := norm_le_lem_319 (α y) l
    have h2 := norm_le_lem_319 (α y) j
    have h3 := h_step_54002 y hy k j
    have h4 := h_step_54002 y hy k l
    have h_step_38824 : ‖h_step_51327 k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y))) := by
      rw [← h_step_19585 y]
      have he := Real.exp_pos (-φ y)
      have key : ‖h_step_51327 k j l y‖ ^ 2 ≤ 4 * B * (aux_sym_1914 (α y) * Real.exp (ψ y)) := by
        refine hsub.trans ?_
        have h_step_36865 : 0 ≤ aux_sym_1914 (α y) := by unfold aux_sym_1914; positivity
        have hBe : 0 ≤ B * Real.exp (ψ y) := by positivity
        nlinarith [mul_le_mul h1 h3 (by positivity) h_step_36865, mul_le_mul h2 h4 (by positivity) h_step_36865]
      calc _ ≤ 4 * B * (aux_sym_1914 (α y) * Real.exp (ψ y)) * Real.exp (-φ y) := by gcongr
        _ = _ := by ring
    exact h_step_38824
  have h_step_21235 : ∀ k, AEStronglyMeasurable (aux_sym_4982 k) (volume.restrict Ω) := by
    intro k
    have h1 : AEStronglyMeasurable (fun y => (η k y : ℂ) * t y) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp (h_step_50033 k).continuous).aestronglyMeasurable.mul ht
    have h2 : AEStronglyMeasurable (fun y => (Real.exp (-ψ y) : ℂ) * ∑ j, α y j * h_step_53960 k y j)
        (volume.restrict Ω) := by
      refine (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_exp.comp_aestronglyMeasurable h_step_38366.neg)).mul ?_
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h_step_5462 j).mul (h_step_16320 k j).aestronglyMeasurable
    exact h1.sub h2
  have hbt : ∀ k, ∀ y ∈ Ω, ENNReal.ofReal (‖aux_sym_4982 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k y hy
    have h_step_38824 := aux_sym_1417 k y hy
    calc ENNReal.ofReal (‖aux_sym_4982 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ ENNReal.ofReal
          (2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
            2 * (n * B) * (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal h_step_38824
      _ = _ := by
        have h_step_36865 : 0 ≤ aux_sym_1914 (α y) := by unfold aux_sym_1914; positivity
        have hnB : 0 ≤ (n : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
        have hX : 0 ≤ ‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) := by positivity
        have hY : 0 ≤ aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y)) := by positivity
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg zero_le_two hnB) hY),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (mul_nonneg zero_le_two hnB),
          ENNReal.ofReal_mul zero_le_two]
        simp
  have h_step_6257 : ∫⁻ y in Ω, (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    have hm1 : AEMeasurable (fun y => ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
        (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable
        ((ht.norm.pow 2).mul (Real.continuous_exp.comp_aestronglyMeasurable
          (h_step_32964.sub (h_step_38366.const_mul 2)).neg)))
    rw [lintegral_add_left' (hm1.const_mul _),
      lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) h_step_24455,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h_step_14822⟩
  have hbg : ∀ k j l, ∀ y ∈ Ω, ENNReal.ofReal (‖h_step_51327 k j l y‖ ^ 2 * Real.exp (-φ y)) ≤ (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k j l y hy
    have h_step_38824 := h_step_31436 k j l y hy
    calc ENNReal.ofReal (‖h_step_51327 k j l y‖ ^ 2 * Real.exp (-φ y)) ≤
          ENNReal.ofReal (4 * B * (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal h_step_38824
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp
  have h_step_2695 : ∫⁻ y in Ω, (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h_step_14822
  have h_step_54442 : ∀ k, AEStronglyMeasurable (h_step_7767 k) (volume.restrict Ω) := fun k =>
    ((Complex.continuous_ofReal.comp (h_step_50033 k).continuous).aestronglyMeasurable).smul hα
  have h_step_15600 : ∀ k j l, AEStronglyMeasurable (h_step_51327 k j l) (volume.restrict Ω) := fun k j l =>
    ((h_step_5462 l).mul (h_step_5769 k j).aestronglyMeasurable).sub ((h_step_5462 j).mul (h_step_5769 k l).aestronglyMeasurable)
  have h_step_17180 : ∀ k y, y ∉ tsupport (fun z => (η k z : ℂ)) →
      h_step_7767 k y = 0 ∧ aux_sym_4982 k y = 0 ∧ ∀ j l, h_step_51327 k j l y = 0 := by
    intro k y hy
    have h2 := deriv_eq_zero_of_complex_lem hy
    have h1 : η k y = 0 := by simpa using image_eq_zero_of_notMem_tsupport hy
    exact ⟨by simp [h_step_1779, h1], by simp [aux_sym_3163, h_step_51641, aux_sym_310, h1, h2], fun j l => by simp [h_step_20840, h_step_48989, aux_sym_1609, h2]⟩
  have h_step_7106 : ∀ {E : Type} [NormedAddCommGroup E] (f : AuxStruct22 n → E),
      AEStronglyMeasurable f (volume.restrict Ω) → (∀ y ∉ Ω, f y = 0) → AEStronglyMeasurable f volume := by
    intro E _ f hf h0
    have : Ω.indicator f = f := indicator_eq_self.2 fun y hy => by
      by_contra h; exact hy (h0 y h)
    rw [← this]; exact (aestronglyMeasurable_indicator_iff h_step_34121).2 hf
  have hfin : ∀ (k : ℕ) (f w : AuxStruct22 n → ℝ) (G : AuxStruct22 n → ENNReal), ContinuousOn w Ω →
      (∀ y ∉ tsupport (fun z => (η k z : ℂ)), f y = 0) → (∀ y, 0 ≤ f y) →
      (∀ y ∈ Ω, ENNReal.ofReal (f y * Real.exp (-w y)) ≤ G y) → ∫⁻ y in Ω, G y ≠ ⊤ →
      ∫⁻ y, ENNReal.ofReal (f y) < ⊤ := by
    intro k f w G hw aux_sym_706 h_step_101 hfG hG
    have hC : IsCompact (tsupport (fun z => (η k z : ℂ))) := (hη k).2.1
    have h_step_9265 := (hη k).2.2
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn ((Real.continuous_exp.comp_continuousOn hw).mono h_step_9265)
    have hsub : (fun y => ENNReal.ofReal (f y)).support ⊆ Ω := fun y hy => by
      by_contra h
      exact hy (by simp [aux_sym_706 y fun h' => h (h_step_9265 h')])
    rw [← setLIntegral_eq_of_support_subset hsub]
    calc ∫⁻ y in Ω, ENNReal.ofReal (f y) ≤ ∫⁻ y in Ω, G y * ENNReal.ofReal (max M 0) := by
          refine setLIntegral_mono' h_step_34121 fun y hy => ?_
          by_cases h_step_32025 : y ∈ tsupport (fun z => (η k z : ℂ))
          · have h1 : Real.exp (w y) ≤ max M 0 := by
              have := hM y h_step_32025
              simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
              exact this.trans (le_max_left _ _)
            have h2 : f y = f y * Real.exp (-w y) * Real.exp (w y) := by
              rw [mul_assoc, ← Real.exp_add]; simp
            have h3 : f y ≤ f y * Real.exp (-w y) * max M 0 := by
              calc f y = f y * Real.exp (-w y) * Real.exp (w y) := h2
                _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (h_step_101 y) (Real.exp_pos _).le)
            calc ENNReal.ofReal (f y) ≤ ENNReal.ofReal (f y * Real.exp (-w y) * max M 0) :=
                  ENNReal.ofReal_le_ofReal h3
              _ = ENNReal.ofReal (f y * Real.exp (-w y)) * ENNReal.ofReal (max M 0) :=
                  ENNReal.ofReal_mul' (le_max_right _ _)
              _ ≤ _ := mul_le_mul_left (hfG y hy) _
          · simp [aux_sym_706 y h_step_32025]
      _ = (∫⁻ y in Ω, G y) * ENNReal.ofReal (max M 0) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top hG.lt_top ENNReal.ofReal_lt_top
  have h_step_26273 : ∀ j, ∫⁻ y in Ω, ENNReal.ofReal (‖α y j‖ ^ 2 * Real.exp (-(φ y - ψ y))) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top h_step_14822 (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (norm_le_lem_319 _ _) (Real.exp_pos _).le))
  have h_step_15443 : ContinuousOn (fun y => (Real.exp (-(φ y - ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub hψ.continuousOn).neg)
  have h_step_25728 : ContinuousOn (fun y => (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)).neg)
  have h_step_24 : ∀ k y, aux_sym_1914 (h_step_7767 k y) ≤ aux_sym_1914 (α y) := by
    intro k y
    unfold aux_sym_1914
    refine Finset.sum_le_sum fun i _ => ?_
    have := h_step_22696 k y
    simp only [h_step_1779, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [this.1, this.2])
  have step : ∀ k, ∫⁻ y in Ω, ENNReal.ofReal (aux_sym_3547 φ₀ y (h_step_7767 k y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y in Ω, ENNReal.ofReal (‖aux_sym_4982 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖h_step_51327 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
    intro k
    set aux_sym_8737 := tsupport (fun z => (η k z : ℂ)) with hCs
    have hC : IsCompact aux_sym_8737 := (hη k).2.1
    have h_step_9265 : aux_sym_8737 ⊆ Ω := (hη k).2.2
    obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ z in 𝓝ˢ aux_sym_8737, η K z = 1 := by
      obtain ⟨K, hK⟩ := hC.elim_directed_cover (fun K => interior {z | ∀ k' ≥ K, η k' z = 1})
        (fun _ => isOpen_interior) (fun y hy => by
          obtain ⟨k₀, hk₀⟩ := (h_step_13322 y (h_step_9265 hy)).2
          exact mem_iUnion.2 ⟨k₀, mem_interior_iff_mem_nhds.2 hk₀⟩)
        (Monotone.directed_le fun K K' hKK' => interior_mono fun z hz k' hk' => hz k' (hKK'.trans hk'))
      exact ⟨K, Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK)
        fun z hz => interior_subset hz K le_rfl⟩
    have hoff : ∀ y ∉ Ω, y ∉ aux_sym_8737 := fun y hy h => hy (h_step_9265 h)
    have h_step_35489 : ∀ θ, auxDef_8083 Ω θ → ∫ y, (∑ j, h_step_7767 k y j * aux_sym_310 θ y (aux_decl_1015 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∫ y, aux_sym_4982 k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
      intro θ hθ
      set θ' : AuxStruct22 n → ℂ := fun z => (η k z : ℂ) * θ z with h_step_23956
      have h_step_6809 : auxDef_8083 Ω θ' := MeasureIntegrableNs2.of_complex_lem_952 h_step_54887 (hη k).1.contDiffOn hθ
      have h_step_44774 : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have h_step_8559 : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have h_step_25383 : ∀ y v, aux_sym_310 θ' y v = η k y * aux_sym_310 θ y v + θ y * aux_sym_310 (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (h_step_8559 y) (h_step_44774 y)
        simp only [aux_sym_310, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have E : ∀ y, (Real.exp (-ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          (Real.exp (-(φ y - ψ y)) : ℂ) := fun y => by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
      set aux_sym_5171 : AuxStruct22 n → ℂ := fun y => ∑ j, α y j * (θ y * h_step_53960 k y j * (Real.exp (-(φ y - ψ y)) : ℂ))
        with hBf
      have hsum : ∀ y (c : ℂ), ∑ j, α y j * (θ y * h_step_53960 k y j * c) = (∑ j, α y j * h_step_53960 k y j) * (θ y * c) :=
        fun y c => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      have aux_sym_1023 : ∀ y, (∑ j, h_step_7767 k y j * aux_sym_310 θ y (aux_decl_1015 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
          (∑ j, α y j * aux_sym_310 θ' y (aux_decl_1015 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - aux_sym_5171 y := by
        intro y
        have h1 : ∑ j, α y j * aux_sym_310 θ' y (aux_decl_1015 j) =
            ∑ j, h_step_7767 k y j * aux_sym_310 θ y (aux_decl_1015 j) + (∑ j, α y j * h_step_53960 k y j) * θ y := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            simp only [h_step_25383, h_step_1779, h_step_51641, Pi.smul_apply, smul_eq_mul]; ring
        rw [h1]; simp only [hBf, hsum]; ring
      have aux_sym_6826 : ∀ y, aux_sym_4982 k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - aux_sym_5171 y := by
        intro y
        simp only [hBf, aux_sym_3163, h_step_23956, hsum, ← E y]
        ring
      have hcomp : ∀ f : AuxStruct22 n → ℂ, ContinuousOn f Ω → ∀ {c : AuxStruct22 n → ℂ} (hc : Continuous c),
          (∀ y ∉ tsupport θ, c y = 0) → ∀ j, Integrable (fun y => α y j * (c y * f y)) (volume.restrict Ω) :=
        fun f hf c hc hc0 j => measure_integrable_of_measurable_lem_3 h_step_34121 hθ.2.1 hθ.2.2 (h_step_5462 j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (h_step_26273 j)
          (hc.continuousOn.mul hf) (fun y hy => by simp [hc0 y hy])
      have hBi : Integrable aux_sym_5171 (volume.restrict Ω) := by
        refine integrable_finsetSum _ fun j _ => ?_
        have := hcomp _ h_step_15443 (c := fun y => θ y * h_step_53960 k y j) ((hθ.1.continuous).mul (h_step_16320 k j))
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) j
        simpa [mul_assoc] using this
      have h_step_51209 : Integrable (fun y => (∑ j, α y j * aux_sym_310 θ' y (aux_decl_1015 j)) * (Real.exp (-(φ y - ψ y)) : ℂ))
          (volume.restrict Ω) := by
        simp only [Finset.sum_mul]
        refine integrable_finsetSum _ fun j _ => ?_
        have hc : Continuous fun y => aux_sym_310 θ' y (aux_decl_1015 j) := by
          have := h_step_6809.1.continuous_fderiv (by simp); simp only [aux_sym_310]; fun_prop
        have := measure_integrable_of_measurable_lem_3 h_step_34121 h_step_6809.2.1 h_step_6809.2.2 (h_step_5462 j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (h_step_26273 j)
          (hc.continuousOn.mul h_step_15443) (fun y hy => by simp [aux_sym_310, deriv_eq_zero_of_complex_lem hy])
        simpa [mul_assoc] using this
      have hTi : Integrable (fun y => t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) (volume.restrict Ω) := by
        have := measure_integrable_of_measurable_lem_3 h_step_34121 h_step_6809.2.1 h_step_6809.2.2 ht
          (w := fun y => φ y - 2 * ψ y) (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)) h_step_24455
          (h_step_6809.1.continuous.continuousOn.mul h_step_25728) (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        simpa [mul_assoc] using this
      calc ∫ y, (∑ j, h_step_7767 k y j * aux_sym_310 θ y (aux_decl_1015 j)) * (Real.exp (-(φ y - ψ y)) : ℂ)
          = ∫ y in Ω, (∑ j, h_step_7767 k y j * aux_sym_310 θ y (aux_decl_1015 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(h_step_17180 k y (hoff y hy)).1]).symm
        _ = ∫ y in Ω, ((∑ j, α y j * aux_sym_310 θ' y (aux_decl_1015 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - aux_sym_5171 y) := by
            simp_rw [aux_sym_1023]
        _ = ∫ y in Ω, (t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - aux_sym_5171 y) := by
            rw [integral_sub h_step_51209 hBi, integral_sub hTi hBi, hT θ' h_step_6809]
        _ = ∫ y in Ω, aux_sym_4982 k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by simp_rw [aux_sym_6826]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(h_step_17180 k y (hoff y hy)).2.1]
    have h_step_55572 : ∀ θ, auxDef_8083 Ω θ → ∀ j l, ∫ y, h_step_51327 k j l y * θ y =
        -∫ y, (h_step_7767 k y l * aux_sym_1609 θ y (aux_decl_1015 j) - h_step_7767 k y j * aux_sym_1609 θ y (aux_decl_1015 l)) := by
      intro θ hθ j l
      set θ' : AuxStruct22 n → ℂ := fun z => (η k z : ℂ) * θ z with h_step_23956
      have h_step_6809 : auxDef_8083 Ω θ' := MeasureIntegrableNs2.of_complex_lem_952 h_step_54887 (hη k).1.contDiffOn hθ
      have h_step_44774 : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have h_step_8559 : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have hdb : ∀ y v, aux_sym_1609 θ' y v = η k y * aux_sym_1609 θ y v + θ y * aux_sym_1609 (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (h_step_8559 y) (h_step_44774 y)
        simp only [aux_sym_1609, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have aux_sym_9569 : ∀ y, α y l * aux_sym_1609 θ' y (aux_decl_1015 j) - α y j * aux_sym_1609 θ' y (aux_decl_1015 l) =
          (h_step_7767 k y l * aux_sym_1609 θ y (aux_decl_1015 j) - h_step_7767 k y j * aux_sym_1609 θ y (aux_decl_1015 l)) + h_step_51327 k j l y * θ y := by
        intro y; simp only [hdb, h_step_1779, h_step_20840, h_step_48989, Pi.smul_apply, smul_eq_mul]; ring
      have h_step_44651 : ∀ i, Continuous fun y => aux_sym_1609 θ y (aux_decl_1015 i) := fun i => by
        have := hθ.1.continuous_fderiv (by simp); simp only [aux_sym_1609]; fun_prop
      have h_step_29796 : Continuous fun y => (η k y : ℂ) := Complex.continuous_ofReal.comp (h_step_50033 k).continuous
      have hP1 : ∀ a b, Integrable (fun y => h_step_7767 k y a * aux_sym_1609 θ y (aux_decl_1015 b)) (volume.restrict Ω) := by
        intro a b
        have := measure_integrable_of_measurable_lem_3 h_step_34121 hθ.2.1 hθ.2.2 (h_step_5462 a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (h_step_26273 a) ((h_step_29796.mul (h_step_44651 b)).continuousOn)
          (fun y hy => by simp [aux_sym_1609, deriv_eq_zero_of_complex_lem hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * ((η k y : ℂ) * aux_sym_1609 θ y (aux_decl_1015 b)) = ((η k y : ℂ) • α y) a * aux_sym_1609 θ y (aux_decl_1015 b)
        rw [Pi.smul_apply, smul_eq_mul]; ring
      have h_step_8187 : ∀ a b, Integrable (fun y => α y a * h_step_10700 k y b * θ y) (volume.restrict Ω) := by
        intro a b
        have := measure_integrable_of_measurable_lem_3 h_step_34121 hθ.2.1 hθ.2.2 (h_step_5462 a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (h_step_26273 a) (((h_step_5769 k b).mul hθ.1.continuous).continuousOn)
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * (h_step_10700 k y b * θ y) = α y a * h_step_10700 k y b * θ y
        ring
      have hPi : Integrable (fun y => h_step_7767 k y l * aux_sym_1609 θ y (aux_decl_1015 j) - h_step_7767 k y j * aux_sym_1609 θ y (aux_decl_1015 l))
          (volume.restrict Ω) := (hP1 l j).sub (hP1 j l)
      have hQi : Integrable (fun y => h_step_51327 k j l y * θ y) (volume.restrict Ω) :=
        ((h_step_8187 l j).sub (h_step_8187 j l)).congr (ae_of_all _ fun y => by
          show α y l * h_step_10700 k y j * θ y - α y j * h_step_10700 k y l * θ y = (α y l * h_step_10700 k y j - α y j * h_step_10700 k y l) * θ y
          ring)
      have h0 := hS θ' h_step_6809 j l
      simp_rw [aux_sym_9569] at h0
      rw [integral_add hPi hQi] at h0
      have e1 : ∫ y in Ω, h_step_51327 k j l y * θ y = ∫ y, h_step_51327 k j l y * θ y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(h_step_17180 k y (hoff y hy)).2.2 j l]
      have e2 : ∫ y in Ω, (h_step_7767 k y l * aux_sym_1609 θ y (aux_decl_1015 j) - h_step_7767 k y j * aux_sym_1609 θ y (aux_decl_1015 l)) =
          ∫ y, (h_step_7767 k y l * aux_sym_1609 θ y (aux_decl_1015 j) - h_step_7767 k y j * aux_sym_1609 θ y (aux_decl_1015 l)) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(h_step_17180 k y (hoff y hy)).1]
      rw [← e1, ← e2]
      linear_combination h0
    have key := MeasurableMeasureNs108.integral_norm_le_of_measurable_lem_2 hW h_step_54887 h_step_47092 hφ₀ hφ hψ h_step_2902 hC h_step_9265 (hη K) hK (h_step_7767 k) (aux_sym_4982 k) (h_step_51327 k)
      (h_step_7106 _ (h_step_54442 k) fun y hy => (h_step_17180 k y (hoff y hy)).1)
      (h_step_7106 _ (h_step_21235 k) fun y hy => (h_step_17180 k y (hoff y hy)).2.1)
      (fun j l => h_step_7106 _ (h_step_15600 k j l) fun y hy => (h_step_17180 k y (hoff y hy)).2.2 j l)
      (fun y hy => (h_step_17180 k y hy).1) (fun y hy => (h_step_17180 k y hy).2.1) (fun y hy j l => (h_step_17180 k y hy).2.2 j l)
      (hfin k (fun y => aux_sym_1914 (h_step_7767 k y)) (fun y => φ y - ψ y)
        (fun y => ENNReal.ofReal (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y))))
        (hφ.continuousOn.sub hψ.continuousOn) (fun y hy => by simp [(h_step_17180 k y hy).1, aux_sym_1914])
        (fun y => by unfold aux_sym_1914; positivity)
        (fun y _ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h_step_24 k y) (Real.exp_pos _).le))
        h_step_14822)
      (hfin k (fun y => ‖aux_sym_4982 k y‖ ^ 2) (fun y => φ y - 2 * ψ y) _
        (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn))
        (fun y hy => by simp [(h_step_17180 k y hy).2.1]) (fun y => by positivity) (hbt k) h_step_6257)
      (fun j l => hfin k (fun y => ‖h_step_51327 k j l y‖ ^ 2) φ _ hφ.continuousOn
        (fun y hy => by simp [(h_step_17180 k y hy).2.2 j l]) (fun y => by positivity) (hbg k j l) h_step_2695)
      h_step_35489 h_step_55572
    have toΩ : ∀ f : AuxStruct22 n → ENNReal, (∀ y ∉ aux_sym_8737, f y = 0) → ∫⁻ y, f y = ∫⁻ y in Ω, f y :=
      fun f hf => (setLIntegral_eq_of_support_subset fun y hy => by
        by_contra h; exact hy (hf y fun h' => h (h_step_9265 h'))).symm
    rw [toΩ _ (fun y hy => by simp [(h_step_17180 k y hy).1, aux_sym_3547]),
      toΩ _ (fun y hy => by simp [(h_step_17180 k y hy).2.1])] at key
    have h_step_50954 : ∀ j l, ∫⁻ y, ENNReal.ofReal (‖h_step_51327 k j l y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y in Ω, ENNReal.ofReal (‖h_step_51327 k j l y‖ ^ 2 * Real.exp (-φ y)) := fun j l =>
      toΩ _ (fun y hy => by simp [(h_step_17180 k y hy).2.2 j l])
    simp only [h_step_50954] at key
    exact key
  have aux_sym_4172 : ∫⁻ y in Ω, ENNReal.ofReal (aux_sym_3547 φ₀ y (α y) * Real.exp (-φ y)) ≤
      liminf (fun k => ∫⁻ y in Ω, ENNReal.ofReal (aux_sym_3547 φ₀ y (h_step_7767 k y) * Real.exp (-φ y))) atTop := by
    have hm : ∀ k, AEMeasurable (fun y => ENNReal.ofReal (aux_sym_3547 φ₀ y (h_step_7767 k y) * Real.exp (-φ y)))
        (volume.restrict Ω) := by
      intro k
      have h_step_54442 : AEStronglyMeasurable (h_step_7767 k) (volume.restrict Ω) :=
        ((Complex.continuous_ofReal.comp (h_step_50033 k).continuous).aestronglyMeasurable).smul hα
      have := (measurable_measure_lem_2 h_step_54887 h_step_47092 h_step_54442).mul (Real.continuous_exp.comp_aestronglyMeasurable h_step_32964.neg)
      exact ENNReal.measurable_ofReal.comp_aemeasurable this.aemeasurable
    calc _ = ∫⁻ y in Ω, liminf (fun k => ENNReal.ofReal (aux_sym_3547 φ₀ y (h_step_7767 k y) * Real.exp (-φ y))) atTop := by
          refine lintegral_congr_ae (ae_restrict_of_forall_mem h_step_34121 fun y hy => ?_)
          refine (Tendsto.liminf_eq ?_).symm
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ev y hy] with k hk
          simp [h_step_1779, hk.1]
      _ ≤ _ := lintegral_liminf_le' hm
  have h_step_41224 : Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖aux_sym_4982 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
      atTop (𝓝 (aux_sym_127 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    rw [h_step_11508]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      exact ((h_step_21235 k).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable (h_step_32964.sub (h_step_38366.const_mul 2)).neg)
    · intro k
      refine ae_restrict_of_forall_mem h_step_34121 fun y hy => ?_
      exact hbt k y hy
    · exact h_step_6257
    · refine ae_restrict_of_forall_mem h_step_34121 fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [aux_sym_3163, h_step_51641, aux_sym_310, hk.1, hk.2]
  have h_step_51413 : ∀ j l, Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖h_step_51327 k j l y‖ ^ 2 * Real.exp (-φ y)))
      atTop (𝓝 0) := by
    intro j l
    have h0 : (0 : ENNReal) = ∫⁻ y in Ω, (0 : ENNReal) := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (aux_sym_1914 (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      refine ((AEStronglyMeasurable.sub ?_ ?_).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable h_step_32964.neg)
      · exact (h_step_5462 l).mul (h_step_5769 k j).aestronglyMeasurable
      · exact (h_step_5462 j).mul (h_step_5769 k l).aestronglyMeasurable
    · intro k
      refine ae_restrict_of_forall_mem h_step_34121 fun y hy => ?_
      exact hbg k j l y hy
    · exact h_step_2695
    · refine ae_restrict_of_forall_mem h_step_34121 fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [h_step_20840, h_step_48989, aux_sym_1609, hk.2]
  have lim : Tendsto (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖aux_sym_4982 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖h_step_51327 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop
      (𝓝 (2 * aux_sym_127 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    have h1 := ENNReal.Tendsto.const_mul h_step_41224 (Or.inr (by norm_num : (2 : ENNReal) ≠ ⊤))
    have h2 : Tendsto (fun k => (∑ j, ∑ l, ∫⁻ y in Ω,
        ENNReal.ofReal (‖h_step_51327 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
        tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun l _ => h_step_51413 j l
      simp only [Finset.sum_const_zero] at this
      simp_rw [div_eq_mul_inv]
      simpa using ENNReal.Tendsto.mul_const this (Or.inr (by simp))
    simpa using h1.add h2
  calc _ ≤ _ := aux_sym_4172
    _ ≤ liminf (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖aux_sym_4982 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖h_step_51327 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop :=
      liminf_le_liminf (Eventually.of_forall step)
    _ = _ := lim.liminf_eq

end aux_sym_5167.AuxNs5459.MeasurableMeasureNs116
