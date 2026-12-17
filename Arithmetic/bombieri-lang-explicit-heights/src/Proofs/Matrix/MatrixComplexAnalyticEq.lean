import Proofs.Measure.MeasureIntegrableIntegral18

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MatrixComplexNs13

variable {N : ℕ}

private lemma eq_of_nhds_lem_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : aux_sym_3547 f y v = aux_sym_3547 g y v := by
  unfold aux_sym_3547
  rw [h.fderiv.fderiv_eq]

private lemma aux_lem_4991 {ψ : AuxStruct22 N → ℝ} (hψ : auxDef_262 ψ) {y : AuxStruct22 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 ψ y :=
  (hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma aux_eq_lem_9314 (hL : matrixComplexAnalyticDef_2) {ψ : AuxStruct22 N → ℝ} (hψ : auxDef_262 ψ) {y : AuxStruct22 N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : AuxStruct22 N) : aux_sym_3547 ψ (c • y) (c • V) = aux_sym_3547 ψ y V := by
  set L : AuxStruct22 N →L[ℂ] AuxStruct22 N := c • ContinuousLinearMap.id ℂ (AuxStruct22 N) with h_step_47527
  have h_step_51729 : ∀ z, L z = c • z := fun z => by simp [h_step_47527]
  have hcomp : ψ ∘ L = ψ := funext fun z => by simp [h_step_51729, hψ.2 c z hc]
  have key := hL.2.1 (AuxStruct22 N) (AuxStruct22 N) ψ L y V (by rw [h_step_51729]; exact aux_lem_4991 hψ (smul_ne_zero hc hy))
    (L.analyticAt y)
  rw [hcomp, L.fderiv, h_step_51729, h_step_51729] at key
  exact key.symm

private lemma eq_of_complex_lem_265 (hL : matrixComplexAnalyticDef_2) {ψ : AuxStruct22 N → ℝ} (hψ : auxDef_262 ψ) {y : AuxStruct22 N}
    (hy : y ≠ 0) (a : ℂ) (V : AuxStruct22 N) : aux_sym_3547 ψ y (a • y + V) = aux_sym_3547 ψ y V := by
  set Φ : ℂ × ℂ → AuxStruct22 N := fun q => (1 + q.1) • y + ((1 + q.1) * q.2) • V with hΦ
  set P : ℂ × ℂ → AuxStruct22 N := fun q => y + q.2 • V with hP
  have h_step_26462 : HasFDerivAt Φ ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight y +
      ((1 + (0 : ℂ × ℂ).1) • ContinuousLinearMap.snd ℂ ℂ ℂ +
        (0 : ℂ × ℂ).2 • ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) := by
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => 1 + q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (0 : ℂ × ℂ) :=
      (hasFDerivAt_fst).const_add 1
    exact (h1.smul_const y).add ((h1.mul hasFDerivAt_snd).smul_const V)
  have h_step_28935 : HasFDerivAt P ((ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) :=
    (hasFDerivAt_snd.smul_const V).const_add y
  have hu : AnalyticAt ℂ (fun q : ℂ × ℂ => 1 + q.1) 0 := analyticAt_const.add analyticAt_fst
  have h_step_3591 : AnalyticAt ℂ Φ 0 :=
    (hu.smul analyticAt_const).add ((hu.mul analyticAt_snd).smul analyticAt_const)
  have hPa : AnalyticAt ℂ P 0 := analyticAt_const.add (analyticAt_snd.smul analyticAt_const)
  have h_step_6692 : Φ 0 = y := by simp [hΦ]
  have hP0 : P 0 = y := by simp [hP]
  have e1 := hL.2.1 (ℂ × ℂ) (AuxStruct22 N) ψ Φ 0 (a, 1) (by rw [h_step_6692]; exact aux_lem_4991 hψ hy) h_step_3591
  have e2 := hL.2.1 (ℂ × ℂ) (AuxStruct22 N) ψ P 0 (a, 1) (by rw [hP0]; exact aux_lem_4991 hψ hy) hPa
  rw [h_step_26462.fderiv, h_step_6692] at e1
  rw [h_step_28935.fderiv, hP0] at e2
  have aux_sym_398 : ψ ∘ Φ =ᶠ[𝓝 0] ψ ∘ P := by
    have aux_sym_8036 : ∀ᶠ q : ℂ × ℂ in 𝓝 0, 1 + q.1 ≠ 0 :=
      (continuous_const.add continuous_fst).continuousAt.eventually_ne (by simp)
    filter_upwards [aux_sym_8036] with q hq
    have : Φ q = (1 + q.1) • P q := by
      simp only [hΦ, hP, smul_add, mul_smul]
    simp only [Function.comp, this, hψ.2 _ _ hq]
  have aux_sym_7858 := eq_of_nhds_lem_4 aux_sym_398 (a, 1)
  simp at e1 e2
  rw [← e1, ← e2, aux_sym_7858]

private lemma norm_le_lem_319 (V : AuxStruct22 N) : ‖V‖ ^ 2 ≤ aux_sym_1914 V := by
  have h0 : 0 ≤ aux_sym_1914 V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ‖V‖ ≤ Real.sqrt (aux_sym_1914 V) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖V j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖V‖ ^ 2 ≤ Real.sqrt (aux_sym_1914 V) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = aux_sym_1914 V := Real.sq_sqrt h0

private lemma aux_eq_lem_2454 (c : ℂ) (y : AuxStruct22 N) : aux_sym_1914 (c • y) = ‖c‖ ^ 2 * aux_sym_1914 y := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma complex_eq_lem_290 (y : AuxStruct22 N) : star y ⬝ᵥ y = (aux_sym_1914 y : ℂ) := by
  simp only [dotProduct, aux_sym_1914, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Complex.conj_mul' (y i)

private lemma aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have : 0 < ‖y i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem aux_ne_zero_lem_354 (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) {N : ℕ} (ψ : AuxStruct22 N → ℝ)
    (hψ : auxDef_262 ψ) : ∃ K : ℝ, ∀ y : AuxStruct22 N, y ≠ 0 → ∀ V, |aux_sym_3547 ψ y V| ≤ K * aux_decl_566 y V := by
  set S : Set (AuxStruct22 N) := {y | aux_sym_1914 y = 1} with h_step_38171
  have h_step_36865 : Continuous (fun y : AuxStruct22 N => aux_sym_1914 y) := by
    unfold aux_sym_1914; fun_prop
  have hS : IsCompact S := by
    refine isCompact_of_isClosed_isBounded (isClosed_eq h_step_36865 continuous_const) ?_
    refine (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : AuxStruct22 N) 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖y‖ ^ 2 ≤ 1 := (norm_le_lem_319 y).trans (le_of_eq hy)
    nlinarith [norm_nonneg y]
  have hS0 : S ⊆ {0}ᶜ := fun y hy h0 => by
    simp only [mem_singleton_iff] at h0
    simp [h_step_38171, h0, aux_sym_1914] at hy
  have hcont : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ ψ) y) {0}ᶜ :=
    (hψ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by simp)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton (by simp)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hcont.mono hS0)
  have h_step_46513 : ∀ y ∈ S, ∀ W : AuxStruct22 N, |aux_sym_3547 ψ y W| ≤ M / 2 * aux_sym_1914 W := by
    intro y hy W
    set D := fderiv ℝ (fderiv ℝ ψ) y
    have h_step_25859 : ‖(I • W : AuxStruct22 N)‖ = ‖W‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : |D W W| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs]; exact D.le_opNorm₂ W W
    have h2 : |D (I • W) (I • W)| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs, ← h_step_25859]; exact D.le_opNorm₂ _ _
    have hD : ‖D‖ ≤ M := hM y hy
    have hW := norm_le_lem_319 W
    have h_step_2902 : aux_sym_3547 ψ y W = (D W W + D (I • W) (I • W)) / 4 := rfl
    rw [h_step_2902, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h3 : |D W W + D (I • W) (I • W)| ≤ 2 * (‖D‖ * ‖W‖ ^ 2) := by
      calc _ ≤ |D W W| + |D (I • W) (I • W)| := abs_add_le _ _
        _ ≤ _ := by nlinarith
    have h4 : ‖D‖ * ‖W‖ ^ 2 ≤ M * aux_sym_1914 W := by
      have : 0 ≤ ‖D‖ := norm_nonneg _
      calc ‖D‖ * ‖W‖ ^ 2 ≤ ‖D‖ * aux_sym_1914 W := mul_le_mul_of_nonneg_left hW this
        _ ≤ M * aux_sym_1914 W := mul_le_mul_of_nonneg_right hD ((sq_nonneg _).trans hW)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have h_step_55764 : ∀ y ∈ S, ∀ V : AuxStruct22 N, |aux_sym_3547 ψ y V| ≤ M / 2 * aux_decl_566 y V := by
    intro y hy V
    have hy0 : y ≠ 0 := fun h => hS0 hy (by simp [h])
    set a := star y ⬝ᵥ V
    set W := V - a • y with hW
    have hVW : V = a • y + W := by rw [hW]; abel
    have h_step_32509 : star y ⬝ᵥ W = 0 := by
      rw [hW, dotProduct_sub, dotProduct_smul, complex_eq_lem_290, show aux_sym_1914 y = 1 from hy]
      simp [a]
    have h_step_38784 : aux_decl_566 y V = aux_sym_1914 W := by
      have := (hG N 0).2 y hy0
      have e := (this.2 W).2.2.2 1 a one_ne_zero
      rw [one_smul, one_smul, add_comm] at e
      rw [hVW, e]
      simp only [aux_decl_566, h_step_32509, norm_zero, show aux_sym_1914 y = 1 from hy]
      ring
    rw [h_step_38784, hVW, eq_of_complex_lem_265 hL hψ hy0]
    exact h_step_46513 y hy W
  refine ⟨M / 2, fun y hy V => ?_⟩
  have hp := aux_lt_lem_788 hy
  set r := Real.sqrt (aux_sym_1914 y)
  have hr : 0 < r := Real.sqrt_pos.2 hp
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have h_step_52055 : c • y ∈ S := by
    show aux_sym_1914 (c • y) = 1
    rw [aux_eq_lem_2454]
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_pow,
      Real.sq_sqrt hp.le, r]
    exact inv_mul_cancel₀ hp.ne'
  have e1 := aux_eq_lem_9314 hL hψ hy hc V
  have e2 := (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc
  rw [zero_smul, add_zero] at e2
  rw [← e1, ← e2]
  exact h_step_55764 _ h_step_52055 _

end aux_sym_5167.AuxNs5459.MatrixComplexNs13
