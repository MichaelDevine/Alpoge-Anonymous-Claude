import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MeasureIntegrableNs28

variable {n : ℕ}

private lemma aux_eq_zero_lem_1781 {β : Type} [Zero β] [TopologicalSpace β] {f : AuxStruct22 n → β} {x : AuxStruct22 n}
    (hx : x ∉ tsupport f) : f x = 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds

private lemma continuous_lem_103 {U : Set (AuxStruct22 n)} {ψ φ : AuxStruct22 n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Continuous (fun x => ψ x * φ x) :=
  ContinuousOn.continuous_of_tsupport_subset (hψ.continuousOn.mul hφ) hU
    ((tsupport_mul_subset_left).trans hs)

private lemma aux_lem_24983 {f g : AuxStruct22 n → ℝ} (hg : HasCompactSupport g)
    (h : Function.support f ⊆ tsupport g) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset hg (isClosed_tsupport f) (closure_minimal h (isClosed_tsupport g))

private lemma integrable_of_continuous_lem_4 {U : Set (AuxStruct22 n)} {ψ φ : AuxStruct22 n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (h_step_20513 : HasCompactSupport ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x => ψ x * φ x) :=
  (continuous_lem_103 hU hψ hφ hs).integrable_of_hasCompactSupport h_step_20513.mul_right

private lemma integral_deriv_eq_lem {χ v : AuxStruct22 n → ℝ} {U : Set (AuxStruct22 n)} (hU : IsOpen U)
    (hχ : ContDiff ℝ 2 χ) (h_step_16723 : HasCompactSupport χ) (hsU : tsupport χ ⊆ U)
    (aux_sym_6589 : ContDiffOn ℝ 2 v U) (u : AuxStruct22 n) :
    ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, fderiv ℝ (fderiv ℝ χ) x u u * v x := by
  have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := aux_sym_6589.fderiv_of_isOpen hU (by norm_num)
  have aux_sym_3543 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
  have h_step_37899 : ∀ x ∈ U, DifferentiableAt ℝ v x := fun x hx =>
    (aux_sym_6589.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  have h_step_44119 : ∀ x ∈ U, HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x := fun x hx =>
    ((hv1.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  set g₁ : AuxStruct22 n → ℝ := fun x => fderiv ℝ v x u with hg₁
  have h_step_44976 : ∀ x ∈ U, HasFDerivAt g₁
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ v) x)) x := fun x hx =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x (h_step_44119 x hx)
  have h_step_43498 : ∀ x ∈ U, fderiv ℝ g₁ x u = fderiv ℝ (fderiv ℝ v) x u u := fun x hx => by
    rw [(h_step_44976 x hx).fderiv]; rfl
  have h_step_18259 : ContinuousOn g₁ U :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp_continuousOn hv1.continuousOn)
  have h_step_44285 : ContinuousOn (fun x => fderiv ℝ g₁ x u) U := by
    have : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ v) x u u) U :=
      ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
        (ContinuousLinearMap.apply ℝ (AuxStruct22 n →L[ℝ] ℝ) u).continuous).comp_continuousOn aux_sym_3543
    exact this.congr fun x hx => h_step_43498 x hx
  have h_step_20672 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have h_step_21211 : ∀ x, DifferentiableAt ℝ χ x := fun x => (hχ.differentiable (by norm_num)) x
  set f₂ : AuxStruct22 n → ℝ := fun x => fderiv ℝ χ x u with hf₂
  have h_step_12269 : ∀ x, HasFDerivAt f₂
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ χ) x)) x := fun x =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
      ((h_step_20672.differentiable (by norm_num)) x).hasFDerivAt
  have hf₂' : ∀ x, fderiv ℝ f₂ x u = fderiv ℝ (fderiv ℝ χ) x u u := fun x => by
    rw [(h_step_12269 x).fderiv]; rfl
  have h_step_21190 : Continuous f₂ :=
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp h_step_20672.continuous
  have h_step_18963 : Continuous (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (AuxStruct22 n →L[ℝ] ℝ) u).continuous).comp
      ((hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have h_step_52000 : Function.support f₂ ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ χ x = 0 := aux_eq_zero_lem_1781 (fun h' => h (tsupport_fderiv_subset ℝ h'))
    simp [hf₂, this]
  have h_step_38626 : tsupport f₂ ⊆ tsupport χ := closure_minimal h_step_52000 (isClosed_tsupport χ)
  have h_step_44229 : HasCompactSupport f₂ := aux_lem_24983 h_step_16723 h_step_52000
  have h_step_5213 : Function.support (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := aux_eq_zero_lem_1781
      (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    simp [this]
  have h_step_29525 : HasCompactSupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    aux_lem_24983 h_step_16723 h_step_5213
  have h_step_35974 : tsupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ :=
    closure_minimal h_step_5213 (isClosed_tsupport χ)
  have hvc : ContinuousOn v U := aux_sym_6589.continuousOn
  have h_step_37265 : ContinuousOn (fun x => fderiv ℝ v x u) U := h_step_18259
  have aux_sym_6716 : ∫ x, χ x * fderiv ℝ g₁ x u = -∫ x, fderiv ℝ χ x u * g₁ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrable_of_continuous_lem_4 hU h_step_21190 h_step_44229 h_step_18259 (h_step_38626.trans hsU))
      (integrable_of_continuous_lem_4 hU hχ.continuous h_step_16723 h_step_44285 hsU)
      (integrable_of_continuous_lem_4 hU hχ.continuous h_step_16723 h_step_18259 hsU)
      (fun x _ => h_step_21211 x)
      (fun x hx => (h_step_44976 x (hsU hx)).differentiableAt)
  have aux_sym_7381 : ∫ x, f₂ x * fderiv ℝ v x u = -∫ x, fderiv ℝ f₂ x u * v x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (by
        have := integrable_of_continuous_lem_4 hU h_step_18963 h_step_29525 hvc (h_step_35974.trans hsU)
        exact this.congr (Eventually.of_forall fun x => by simp only [hf₂' x]))
      (integrable_of_continuous_lem_4 hU h_step_21190 h_step_44229 h_step_37265 (h_step_38626.trans hsU))
      (integrable_of_continuous_lem_4 hU h_step_21190 h_step_44229 hvc (h_step_38626.trans hsU))
      (fun x _ => (h_step_12269 x).differentiableAt)
      (fun x hx => h_step_37899 x (hsU (h_step_38626 hx)))
  have lhs : ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, χ x * fderiv ℝ g₁ x u := by
    congr 1; funext x
    by_cases hx : x ∈ U
    · rw [h_step_43498 x hx]
    · have : χ x = 0 := aux_eq_zero_lem_1781 (fun h => hx (hsU h))
      simp [this]
  rw [lhs, aux_sym_6716]
  change -∫ x, f₂ x * fderiv ℝ v x u = _
  rw [aux_sym_7381, neg_neg]
  congr 1; funext x; rw [hf₂' x]

theorem integral_dist_le_lem_2 {n : ℕ} (y₀ : AuxStruct22 n) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (b : ℝ) (v : AuxStruct22 n → ℝ), (∀ y ∈ ball y₀ r₂, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball y₀ r₂, |v y| ≤ b) → (∀ y ∈ ball y₀ r₂, 0 ≤ sumDef_164 v y) →
        ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (sumDef_164 v y) ≤ ENNReal.ofReal b * C := by
  let χ : ContDiffBump y₀ := ⟨r₁, (r₁ + r₂) / 2, h₁, by linarith⟩
  have hχ : ContDiff ℝ 2 χ := χ.contDiff
  have h_step_16723 : HasCompactSupport χ := χ.hasCompactSupport
  set U : Set (AuxStruct22 n) := ball y₀ r₂ with h_step_6651
  have hU : IsOpen U := isOpen_ball
  have hsU : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by simp [χ]; linarith)
  set Q : (AuxStruct22 n → ℝ) → AuxStruct22 n → AuxStruct22 n → ℝ := fun f x u => fderiv ℝ (fderiv ℝ f) x u u with hQ
  have aux_sym_6778 : ∀ (f : AuxStruct22 n → ℝ) x, sumDef_164 f x = ∑ j, (Q f x (aux_decl_1015 j) + Q f x (I • aux_decl_1015 j)) / 4 := by
    intro f x; rfl
  set T : AuxStruct22 n → ℝ := sumDef_164 χ with hT
  have h_step_46616 : Continuous (fderiv ℝ (fderiv ℝ χ)) :=
    (hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have h_step_4439 : ∀ u, Continuous (fun x => Q χ x u) := fun u =>
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (AuxStruct22 n →L[ℝ] ℝ) u).continuous).comp h_step_46616
  have h_step_13241 : Continuous T := by
    have : T = fun x => ∑ j, (Q χ x (aux_decl_1015 j) + Q χ x (I • aux_decl_1015 j)) / 4 := funext fun x => aux_sym_6778 χ x
    rw [this]
    exact continuous_finsetSum _ fun j _ => ((h_step_4439 _).add (h_step_4439 _)).div_const _
  have aux_sym_4786 : ∀ x, x ∉ tsupport χ → T x = 0 := by
    intro x hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := aux_eq_zero_lem_1781
      (fun h' => hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    rw [hT, aux_sym_6778]; simp [hQ, this]
  have hTs : Function.support T ⊆ tsupport χ := fun x hx => by
    by_contra h; exact hx (aux_sym_4786 x h)
  have h_step_2200 : HasCompactSupport T := aux_lem_24983 h_step_16723 hTs
  have h_step_20857 : tsupport T ⊆ U := (closure_minimal hTs (isClosed_tsupport χ)).trans hsU
  refine ⟨ENNReal.ofReal (∫ x, |T x|), ENNReal.ofReal_ne_top, ?_⟩
  intro b v aux_sym_6589 hb hnn
  have aux_sym_989 : 0 ≤ b := (abs_nonneg _).trans (hb y₀ (mem_ball_self (h₁.trans h₁₂)))
  have hvU : ContDiffOn ℝ 2 v U := fun x hx => (aux_sym_6589 x hx).contDiffWithinAt
  have hvc : ContinuousOn v U := hvU.continuousOn
  have h_step_40344 : ∀ u, ContinuousOn (fun x => Q v x u) U := fun u => by
    have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := hvU.fderiv_of_isOpen hU (by norm_num)
    have aux_sym_3543 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
      (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
    exact ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (AuxStruct22 n →L[ℝ] ℝ) u).continuous).comp_continuousOn aux_sym_3543
  have h_step_29459 : ∀ u, Integrable (fun x => χ x * Q v x u) := fun u =>
    integrable_of_continuous_lem_4 hU hχ.continuous h_step_16723 (h_step_40344 u) hsU
  have h_step_13889 : ∀ u, Integrable (fun x => Q χ x u * v x) := fun u => by
    have aux_sym_10045 : Function.support (fun x => Q χ x u) ⊆ tsupport χ := by
      intro x hx
      by_contra h
      apply hx
      have : fderiv ℝ (fderiv ℝ χ) x = 0 := aux_eq_zero_lem_1781
        (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
      simp [hQ, this]
    exact integrable_of_continuous_lem_4 hU (h_step_4439 u) (aux_lem_24983 h_step_16723 aux_sym_10045) hvc
      ((closure_minimal aux_sym_10045 (isClosed_tsupport χ)).trans hsU)
  have h_step_10237 : ∀ u, ∫ x, χ x * Q v x u = ∫ x, Q χ x u * v x := fun u =>
    integral_deriv_eq_lem hU hχ h_step_16723 hsU hvU u
  have h_step_11461 : (fun x => χ x * sumDef_164 v x) =
      fun x => ∑ j, (χ x * Q v x (aux_decl_1015 j) + χ x * Q v x (I • aux_decl_1015 j)) / 4 := by
    funext x; rw [aux_sym_6778, Finset.mul_sum]; congr 1; funext j; ring
  have h_step_3676 : (fun x => T x * v x) =
      fun x => ∑ j, (Q χ x (aux_decl_1015 j) * v x + Q χ x (I • aux_decl_1015 j) * v x) / 4 := by
    funext x; rw [hT, aux_sym_6778, Finset.sum_mul]; congr 1; funext j; ring
  have hint : Integrable (fun x => χ x * sumDef_164 v x) := by
    rw [h_step_11461]
    exact integrable_finsetSum _ fun j _ => ((h_step_29459 _).add (h_step_29459 _)).div_const _
  have h_step_26484 : Integrable (fun x => T x * v x) := by
    rw [h_step_3676]
    exact integrable_finsetSum _ fun j _ => ((h_step_13889 _).add (h_step_13889 _)).div_const _
  have heq : ∫ x, χ x * sumDef_164 v x = ∫ x, T x * v x := by
    have aux_sym_7635 : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (χ x * Q v x (aux_decl_1015 j) + χ x * Q v x (I • aux_decl_1015 j)) / 4) :=
      fun j _ => ((h_step_29459 _).add (h_step_29459 _)).div_const _
    have aux_sym_4725 : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (Q χ x (aux_decl_1015 j) * v x + Q χ x (I • aux_decl_1015 j) * v x) / 4) :=
      fun j _ => ((h_step_13889 _).add (h_step_13889 _)).div_const _
    rw [h_step_11461, h_step_3676, integral_finsetSum _ aux_sym_7635, integral_finsetSum _ aux_sym_4725]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_div, integral_div, integral_add (h_step_29459 _) (h_step_29459 _),
      integral_add (h_step_13889 _) (h_step_13889 _), h_step_10237, h_step_10237]
  have hnn' : ∀ x, 0 ≤ χ x * sumDef_164 v x := by
    intro x
    by_cases hx : x ∈ U
    · exact mul_nonneg (χ.nonneg' x) (hnn x hx)
    · have : χ x = 0 := aux_eq_zero_lem_1781 (fun h => hx (hsU h))
      simp [this]
  have hbound : ∫ x, T x * v x ≤ ∫ x, |T x| * b := by
    refine integral_mono h_step_26484 ((h_step_13241.abs.integrable_of_hasCompactSupport h_step_2200.abs).mul_const b) ?_
    intro x
    by_cases hx : x ∈ U
    · calc T x * v x ≤ |T x * v x| := le_abs_self _
        _ = |T x| * |v x| := abs_mul _ _
        _ ≤ |T x| * b := mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)
    · have : T x = 0 := aux_sym_4786 x (fun h => hx (hsU h))
      simp [this]
  calc ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (sumDef_164 v y)
      = ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (χ y * sumDef_164 v y) := by
        refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
        rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
    _ ≤ ∫⁻ y, ENNReal.ofReal (χ y * sumDef_164 v y) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y, χ y * sumDef_164 v y) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn')).symm
    _ ≤ ENNReal.ofReal (∫ x, |T x| * b) := by rw [heq]; exact ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal b * ENNReal.ofReal (∫ x, |T x|) := by
        rw [integral_mul_const, mul_comm, ENNReal.ofReal_mul aux_sym_989]

end aux_sym_5167.AuxNs5459.MeasureIntegrableNs28
