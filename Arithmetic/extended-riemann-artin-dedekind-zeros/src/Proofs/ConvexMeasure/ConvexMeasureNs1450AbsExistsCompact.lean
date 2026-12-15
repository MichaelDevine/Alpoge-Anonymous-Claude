module

public import Proofs.ConvexMeasure.ConvexMeasureNs1450NormAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1450AbsExists54
public import Mathlib.Analysis.Fourier.Inversion

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs1450

open Complex MeasureTheory Filter Topology
open scoped FourierTransform

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace ConvexMeasureNs122

theorem abs_exists_of_compact_lem {T : ℝ} {f : ℝ → ℝ} (hbv : BoundedVariationOn f (Set.Icc 0 T))
    (hz : ∀ u, u ∉ Set.Icc 0 T → f u = 0) : ∃ M : ℝ, ∀ u, |f u| ≤ M := by
  by_cases hT : (0 : ℝ) ≤ T
  · refine ⟨|f 0| + (eVariationOn f (Set.Icc 0 T)).toReal, fun u => ?_⟩
    by_cases hu : u ∈ Set.Icc 0 T
    · have h := hbv.dist_le hu (Set.left_mem_Icc.2 hT)
      rw [Real.dist_eq] at h
      have h' := abs_sub_abs_le_abs_sub (f u) (f 0)
      linarith
    · rw [hz u hu, abs_zero]
      exact add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  · refine ⟨0, fun u => ?_⟩
    have hu : u ∉ Set.Icc 0 T := fun h => hT (h.1.trans h.2)
    rw [hz u hu, abs_zero]

theorem cont_abs_not_lem {T : ℝ} {f : ℝ → ℝ}
    (hbv : BoundedVariationOn f (Set.Icc 0 T)) (hz : ∀ u, u ∉ Set.Icc 0 T → f u = 0) :
    {x | ¬ContinuousAt f x}.Countable := by
  obtain ⟨p, q, hp, hq, hf⟩ := hbv.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  refine (((Set.countable_singleton (0 : ℝ)).union (Set.countable_singleton T)).union
    (hp.countable_not_continuousWithinAt.union hq.countable_not_continuousWithinAt)).mono ?_
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  by_contra coeff_ne_zero_of_val_lem
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, not_or, not_and,
    not_not] at coeff_ne_zero_of_val_lem
  obtain ⟨⟨h0, h_step_hyp_20156⟩, hpx, h_ideal_hyp_46⟩ := coeff_ne_zero_of_val_lem
  apply hx
  by_cases hmem : x ∈ Set.Icc 0 T
  · have hI : x ∈ Set.Ioo 0 T :=
      ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0), lt_of_le_of_ne hmem.2 h_step_hyp_20156⟩
    have hw : ContinuousWithinAt f (Set.Icc 0 T) x := by
      rw [hf]
      exact (hpx hmem).sub (h_ideal_hyp_46 hmem)
    exact hw.continuousAt (Icc_mem_nhds hI.1 hI.2)
  · have hn : (Set.Icc 0 T)ᶜ ∈ 𝓝 x := isClosed_Icc.isOpen_compl.mem_nhds hmem
    have he : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] f :=
      Filter.eventually_of_mem hn (fun u hu => (hz u hu).symm)
    exact continuousAt_const.congr he

theorem convex_measure_eq_zero_lem_564 {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsSuppSubsetPred4 T F) (σ : G) {y : ℝ}
    (hy : T < |y|) : IsWittProdEqZeroPred T F σ y = 0 := by
  unfold IsWittProdEqZeroPred
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro u hu
  rw [Set.uIcc_of_le hT.le] at hu
  have hn : u - y ∉ Set.Icc 0 T := by
    rintro ⟨h1, h2⟩
    rcases lt_abs.1 hy with h | h <;> linarith [hu.1, hu.2]
  simp only [(hF τ).2.2 _ hn, zero_mul]

theorem cont_prop_lem_86 {T : ℝ} {F : G → ℝ → ℝ} (hF : IsSuppSubsetPred4 T F) (σ : G) :
    Continuous (IsWittProdEqZeroPred T F σ) := by
  have hb : ∀ τ, ∃ M : ℝ, ∀ u, |F τ u| ≤ M := fun τ => abs_exists_of_compact_lem (hF τ).2.1 (hF τ).2.2
  choose M hM using hb
  show Continuous fun y => ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (σ * τ) u
  refine continuous_finset_sum _ fun τ _ => continuous_iff_continuousAt.2 fun sumDef_200 => ?_
  have hD := cont_abs_not_lem (hF τ).2.1 (hF τ).2.2
  have h_step_hyp_34084 : volume ((fun x => x + sumDef_200) '' {x | ¬ContinuousAt (F τ) x}) = 0 :=
    (hD.image _).measure_zero _
  have hae : ∀ᵐ u ∂volume, ContinuousAt (F τ) (u - sumDef_200) := by
    rw [ae_iff]
    refine measure_mono_null ?_ h_step_hyp_34084
    intro u hu
    exact ⟨u - sumDef_200, hu, by ring⟩
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ => M τ * M (σ * τ)) ?_ ?_ intervalIntegrable_const ?_
  · exact Filter.Eventually.of_forall fun y =>
      (((hF τ).1.comp (measurable_id.sub_const y)).mul (hF (σ * τ)).1).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y => ae_of_all _ fun u _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM τ _) (hM _ u) (abs_nonneg _) ((abs_nonneg _).trans (hM τ 0))
  · filter_upwards [hae] with u hu _
    exact (hu.comp_of_eq (continuousAt_const.sub continuousAt_id) rfl).mul continuousAt_const

theorem convex_measure_eq_of_cont_lem_36 {T : ℝ} {F : G → ℝ → ℝ} (hF : IsSuppSubsetPred4 T F) (σ : G) (c : ℝ) :
    Continuous fun x : ℝ => (IsWittProdEqZeroPred T F σ x : ℂ) * cexp (c * x) :=
  (continuous_ofReal.comp (cont_prop_lem_86 hF σ)).mul (by fun_prop)

theorem convex_measure_eq_of_integrable_lem_2 {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsSuppSubsetPred4 T F) (σ : G) (c : ℝ) :
    Integrable fun x : ℝ => (IsWittProdEqZeroPred T F σ x : ℂ) * cexp (c * x) := by
  refine (convex_measure_eq_of_cont_lem_36 hF σ c).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun x hx => ?_
  have hlt : T < |x| := by
    by_contra h
    exact hx (abs_le.1 (not_lt.1 h))
  simp [convex_measure_eq_zero_lem_564 hT hF σ hlt]

theorem convex_measure_eq_lem_2254 {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsSuppSubsetPred4 T F) (σ : G) (c w : ℝ) :
    𝓕 (fun x : ℝ => (IsWittProdEqZeroPred T F σ x : ℂ) * cexp (c * x)) w =
      sumDef_638 T F σ (c + ((-2 * Real.pi * w : ℝ) : ℂ) * I) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← convex_measure_eq_of_integral_lem_12 hT hF σ]
  congr 1
  ext v
  rw [smul_eq_mul, show ((c : ℂ) + ((-2 * Real.pi * w : ℝ) : ℂ) * I) * v =
    c * v + ((-2 * Real.pi * v * w : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_add]
  ring

theorem norm_abs_le_lem_94 {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsSuppSubsetPred4 T F)
    (σ : G) (c : ℝ) :
    ∃ K : ℝ, ∀ t : ℝ, ‖sumDef_638 T F σ (c + t * I)‖ ≤ K / (1 + |t|) ^ 2 := by
  have hd : ∀ τ, ∃ C : ℝ, ∀ a t : ℝ, -|c| ≤ a → a ≤ |c| →
      ‖integralDef_12 T (F τ) (a + t * I)‖ ≤ C / (1 + |t|) :=
    fun τ => norm_abs_le_of_measurable_lem hT (hF τ).1 (hF τ).2.1 (-|c|) |c|
  choose C hC using hd
  refine ⟨∑ τ : G, C (σ * τ) * C τ, fun t => ?_⟩
  unfold sumDef_638
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [norm_mul]
  have h1 := hC (σ * τ) c t (neg_abs_le c) (le_abs_self c)
  have h2 : ‖integralDef_12 T (F τ) (-(c + t * I))‖ ≤ C τ / (1 + |t|) := by
    have h := hC τ (-c) (-t) (neg_le_neg (le_abs_self c)) (neg_le_abs c)
    rw [abs_neg] at h
    have he : -((c : ℂ) + t * I) = ((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [he]
    exact h
  calc _ ≤ C (σ * τ) / (1 + |t|) * (C τ / (1 + |t|)) :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = _ := by rw [div_mul_div_comm, sq]

theorem integrable_eq_lem_10 {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsSuppSubsetPred4 T F) (σ : G)
    (c : ℝ) : Integrable (𝓕 fun x : ℝ => (IsWittProdEqZeroPred T F σ x : ℂ) * cexp (c * x)) := by
  obtain ⟨K, hK⟩ := norm_abs_le_lem_94 hT hF σ c
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0)
  have hcont : Continuous (𝓕 fun x : ℝ => (IsWittProdEqZeroPred T F σ x : ℂ) * cexp (c * x)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by simpa only [innerₗ_apply_apply] using (continuous_inner : Continuous fun p : ℝ × ℝ =>
        inner ℝ p.1 p.2)) (convex_measure_eq_of_integrable_lem_2 hT hF σ c)
  have hbound : ∀ w : ℝ, ‖(𝓕 fun x : ℝ => (IsWittProdEqZeroPred T F σ x : ℂ) * cexp (c * x)) w‖ ≤
      K * (1 + ‖w‖) ^ (-(2 : ℝ)) := by
    intro w
    rw [convex_measure_eq_lem_2254 hT hF σ c w]
    refine (hK _).trans ?_
    have hw : |w| ≤ |-2 * Real.pi * w| := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      norm_num
      nlinarith [Real.pi_gt_three, abs_nonneg w]
    rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left hK0 (by positivity) (pow_le_pow_left₀ (by positivity)
      (by linarith) 2)
  exact ((integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)).const_mul K).mono'
    hcont.aestronglyMeasurable (ae_of_all _ hbound)

end ConvexMeasureNs122

open ConvexMeasureNs122 in
theorem convex_measure_eq_of_integral_lem_6 {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsSuppSubsetPred4 T F) (σ : G)
    (c y : ℝ) :
    1 / (2 * Real.pi) * ∫ t : ℝ, sumDef_638 T F σ (c + t * I) * cexp (-((c + t * I) * y)) =
      IsWittProdEqZeroPred T F σ y := by
  have hinv := (convex_measure_eq_of_integrable_lem_2 hT hF σ c).fourierInv_fourier_eq (integrable_eq_lem_10 hT hF σ c)
    (convex_measure_eq_of_cont_lem_36 hF σ c).continuousAt (v := y)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  simp only [convex_measure_eq_lem_2254 hT hF σ c, smul_eq_mul] at hinv
  have h_exp_le_hyp_16 := Measure.integral_comp_mul_left
    (fun t : ℝ => cexp (((t * -y : ℝ) : ℂ) * I) * sumDef_638 T F σ (c + (t : ℂ) * I))
    (-2 * Real.pi)
  have ha : |(-2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := by
    rw [abs_inv, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
  rw [ha, Complex.real_smul] at h_exp_le_hyp_16
  have key : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ t : ℝ, cexp (((t * -y : ℝ) : ℂ) * I) * sumDef_638 T F σ (c + (t : ℂ) * I) =
        (IsWittProdEqZeroPred T F σ y : ℂ) * cexp (c * y) := h_exp_le_hyp_16.symm.trans hinv
  have hg : ∀ t : ℝ, sumDef_638 T F σ (c + t * I) * cexp (-((c + t * I) * y)) =
      cexp (-(c * y)) * (cexp (((t * -y : ℝ) : ℂ) * I) * sumDef_638 T F σ (c + (t : ℂ) * I)) := by
    intro t
    rw [show -(((c : ℂ) + t * I) * y) = -(c * y) + ((t * -y : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add]
    ring
  simp_rw [hg]
  rw [integral_const_mul]
  calc _ = cexp (-(c * y)) * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ∫ t : ℝ, cexp (((t * -y : ℝ) : ℂ) * I) * sumDef_638 T F σ (c + (t : ℂ) * I)) := by
          push_cast
          ring
    _ = cexp (-(c * y)) * ((IsWittProdEqZeroPred T F σ y : ℂ) * cexp (c * y)) := by rw [key]
    _ = IsWittProdEqZeroPred T F σ y := by
      rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

end ArtinDedekindLSeries.ConvexMeasureNs1450
