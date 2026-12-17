import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs1750

open Filter Topology Metric
open scoped ContDiff

def aux_sym_302 (w : ℂ) : ℝ := Real.smoothTransition (8 * ‖w‖ ^ 2 - 1)

def aux_decl_200 (w : ℂ) : ℂ := -((aux_sym_302 w : ℂ) * w⁻¹)

lemma eq_zero_of_complex_norm_lem_4 {w : ℂ} (hw : ‖w‖ ^ 2 < 1 / 8) : aux_sym_302 w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma aux_lem_25019 {w : ℂ} (hw : 1 / 2 ≤ ‖w‖) : aux_sym_302 w = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

lemma aux_lem_12054 : ContDiff ℝ ∞ aux_sym_302 :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)

lemma aux_lem_13022 : ContDiff ℝ ∞ aux_decl_200 := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · have hU : IsOpen {u : ℂ | ‖u‖ ^ 2 < 1 / 8} :=
      isOpen_lt (continuous_norm.pow 2) continuous_const
    have hmem : w ∈ {u : ℂ | ‖u‖ ^ 2 < 1 / 8} := by simp [hw]
    have aux_sym_398 : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 w] aux_decl_200 := by
      filter_upwards [hU.mem_nhds hmem] with u hu
      simp [aux_decl_200, eq_zero_of_complex_norm_lem_4 hu]
    exact contDiffAt_const.congr_of_eventuallyEq aux_sym_398.symm
  · have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => (aux_sym_302 u : ℂ)) w :=
      (Complex.ofRealCLM.contDiff.comp aux_lem_12054).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun u : ℂ => u⁻¹) w := contDiffAt_inv ℝ hw
    exact (h1.mul h2).neg

lemma complex_lem_210 (ε : ℝ) : ContDiff ℝ ∞ (fun z : ℂ => ε⁻¹ • aux_decl_200 (ε⁻¹ • z)) :=
  (aux_lem_13022.comp (contDiff_const_smul ε⁻¹)).const_smul ε⁻¹

lemma complex_eq_lem_376 (w : ℂ) : 1 + w * aux_decl_200 w = ((1 - aux_sym_302 w : ℝ) : ℂ) := by
  by_cases hw : w = 0
  · subst hw
    have : aux_sym_302 0 = 0 := eq_zero_of_complex_norm_lem_4 (by simp)
    simp [aux_decl_200, this]
  · simp only [aux_decl_200]
    have : w * -((aux_sym_302 w : ℂ) * w⁻¹) = -(aux_sym_302 w : ℂ) := by field_simp
    rw [this]; push_cast; ring

lemma eq_zero_of_complex_norm_lem_6 {w : ℂ} (hw : 1 / 2 < ‖w‖) : AuxNs5459.aux_sym_1609 aux_decl_200 w 1 = 0 := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw; linarith
  have hU : IsOpen {u : ℂ | 1 / 2 < ‖u‖} := isOpen_lt continuous_const continuous_norm
  have aux_sym_398 : aux_decl_200 =ᶠ[𝓝 w] fun u => -u⁻¹ := by
    filter_upwards [hU.mem_nhds hw] with u hu
    simp [aux_decl_200, aux_lem_25019 (le_of_lt hu)]
  have hd : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => -u⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(-(w ^ 2)⁻¹))).restrictScalars ℝ) w :=
    ((hasDerivAt_inv hw0).neg).hasFDerivAt.restrictScalars ℝ
  rw [AuxNs5459.aux_sym_1609, aux_sym_398.fderiv_eq, hd.fderiv]
  simp
  ring_nf
  simp [Complex.I_sq]

lemma norm_le_lem_35 : ∃ B : ℝ, 0 ≤ B ∧ ∀ w, ‖AuxNs5459.aux_sym_1609 aux_decl_200 w 1‖ ≤ B := by
  have hc : Continuous fun w => fderiv ℝ aux_decl_200 w :=
    aux_lem_13022.continuous_fderiv (by simp)
  have hg : Continuous fun w => AuxNs5459.aux_sym_1609 aux_decl_200 w 1 := by
    unfold AuxNs5459.aux_sym_1609
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ 1
  · exact (hC w (by simpa using hw)).trans (le_max_left _ _)
  · rw [eq_zero_of_complex_norm_lem_6 (by linarith)]; simp

end AuxNs1750

theorem AuxNs1750 : auxDef_8370 := by
  intro _
  obtain ⟨B, hB0, hB⟩ := AuxNs289.AuxNs1750.norm_le_lem_35
  refine ⟨B, fun ε hε => ⟨fun z => ε⁻¹ • AuxNs289.AuxNs1750.aux_decl_200 (ε⁻¹ • z), ?_, fun z => ?_⟩⟩
  · exact AuxNs289.AuxNs1750.complex_lem_210 ε
  have key : 1 + z * (ε⁻¹ • AuxNs289.AuxNs1750.aux_decl_200 (ε⁻¹ • z))
      = ((1 - AuxNs289.AuxNs1750.aux_sym_302 (ε⁻¹ • z) : ℝ) : ℂ) := by
    rw [mul_smul_comm, ← smul_mul_assoc, AuxNs289.AuxNs1750.complex_eq_lem_376]
  have hm := (AuxNs289.AuxNs1750.aux_lem_13022.differentiable (by simp) (ε⁻¹ • z)).hasFDerivAt
  have hi : HasFDerivAt (fun x : ℂ => ε⁻¹ • x) (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have hh : HasFDerivAt (fun z => ε⁻¹ • AuxNs289.AuxNs1750.aux_decl_200 (ε⁻¹ • z))
      (ε⁻¹ • (fderiv ℝ AuxNs289.AuxNs1750.aux_decl_200 (ε⁻¹ • z)).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
    (hm.comp z hi).const_smul ε⁻¹
  have hd : AuxNs5459.aux_sym_1609 (fun z => ε⁻¹ • AuxNs289.AuxNs1750.aux_decl_200 (ε⁻¹ • z)) z 1
      = ((ε⁻¹) ^ 2 : ℝ) • AuxNs5459.aux_sym_1609 AuxNs289.AuxNs1750.aux_decl_200 (ε⁻¹ • z) 1 := by
    rw [AuxNs5459.aux_sym_1609, AuxNs5459.aux_sym_1609, hh.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul]
    simp only [Complex.real_smul]
    push_cast
    ring
  refine ⟨?_, ?_, fun hz => ?_⟩
  · rw [key, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h0 := Real.smoothTransition.nonneg (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    have h1 := Real.smoothTransition.le_one (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    simp only [AuxNs289.AuxNs1750.aux_sym_302]
    constructor <;> linarith
  · rw [hd, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (ε⁻¹) ^ 2 * ‖AuxNs5459.aux_sym_1609 AuxNs289.AuxNs1750.aux_decl_200 (ε⁻¹ • z) 1‖ ≤ (ε⁻¹) ^ 2 * B := by
          gcongr; exact hB _
      _ = B / ε ^ 2 := by field_simp
  · rw [key, AuxNs289.AuxNs1750.aux_lem_25019]
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [le_inv_mul_iff₀ hε]
      linarith

end aux_sym_5167.aux_sym_7962.AuxNs289
