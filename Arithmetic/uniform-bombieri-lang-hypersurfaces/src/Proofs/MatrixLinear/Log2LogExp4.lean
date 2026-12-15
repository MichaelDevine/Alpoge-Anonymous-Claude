import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2

private def logExpDef_4 (w s : ℝ) : ℝ := w * Real.log (1 + Real.exp (s / w))

private def expDef_56 (w s : ℝ) : ℝ := Real.exp (s / w) / (1 + Real.exp (s / w))

private lemma has_deriv_exp_eq_lem (w : ℝ) : ContDiff ℝ ∞ (logExpDef_4 w) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_id.div_const w).exp).log fun s => by positivity)

private lemma has_deriv_exp_eq_lem_2 (w s : ℝ) :
    HasDerivAt (fun s => Real.exp (s / w)) (Real.exp (s / w) * (1 / w)) s :=
  ((hasDerivAt_id s).div_const w).exp

private lemma deriv_eq_lem_496 {w : ℝ} (hw : w ≠ 0) : deriv (logExpDef_4 w) = expDef_56 w := by
  funext s
  have h := (((has_deriv_exp_eq_lem_2 w s).const_add 1).log (by positivity)).const_mul w
  rw [show logExpDef_4 w = fun s => w * Real.log (1 + Real.exp (s / w)) from rfl, h.deriv, expDef_56]
  field_simp

private lemma deriv_eq_lem_616 {w : ℝ} (hw : w ≠ 0) (s : ℝ) :
    deriv (expDef_56 w) s = expDef_56 w s * (1 - expDef_56 w s) / w := by
  have h := (has_deriv_exp_eq_lem_2 w s).div ((has_deriv_exp_eq_lem_2 w s).const_add 1) (by positivity)
  have h' : HasDerivAt (fun s => Real.exp (s / w) / (1 + Real.exp (s / w)))
      ((Real.exp (s / w) * (1 / w) * (1 + Real.exp (s / w)) - Real.exp (s / w) * (Real.exp (s / w) * (1 / w))) /
        (1 + Real.exp (s / w)) ^ 2) s := h
  rw [show expDef_56 w = fun s => Real.exp (s / w) / (1 + Real.exp (s / w)) from rfl,
    h'.deriv]
  have : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  field_simp

private lemma matrix_linear_lt_lem_390 (w s : ℝ) : 0 < expDef_56 w s := by
  unfold expDef_56; positivity

private lemma matrix_linear_le_lem_1356 (w s : ℝ) : expDef_56 w s < 1 := by
  unfold expDef_56
  rw [div_lt_one (by positivity)]
  linarith

private lemma log_exp_le_lem_48 {w : ℝ} (hw : 0 ≤ w) (s : ℝ) : 0 ≤ logExpDef_4 w s :=
  mul_nonneg hw (Real.log_nonneg (by linarith [Real.exp_pos (s / w)]))

private lemma log_exp_le_lem_148 {w : ℝ} (hw : 0 < w) (s : ℝ) : s - logExpDef_4 w s ≤ 0 := by
  unfold logExpDef_4
  have h : s / w ≤ Real.log (1 + Real.exp (s / w)) := by
    have := Real.log_le_log (Real.exp_pos (s / w)) (by linarith : Real.exp (s / w) ≤ 1 + Real.exp (s / w))
    rwa [Real.log_exp] at this
  have := mul_le_mul_of_nonneg_left h hw.le
  rw [mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma log_le_lem_112 {w s : ℝ} (hw : 0 < w) (h : expDef_56 w s ≤ 1 / 2) :
    logExpDef_4 w s ≤ w * Real.log 2 := by
  unfold expDef_56 at h
  unfold logExpDef_4
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [div_le_iff₀ hp] at h
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (by linarith)) hw.le

private lemma exp_le_lem_504 {w s : ℝ} (h : 1 / 2 ≤ expDef_56 w s) : 1 ≤ Real.exp (s / w) := by
  unfold expDef_56 at h
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [le_div_iff₀ hp] at h
  linarith

private lemma matrix_linear_le_lem_804 {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ expDef_56 w s) : 0 ≤ s := by
  have h1 := exp_le_lem_504 h
  have h2 : 0 ≤ s / w := by
    have := Real.log_nonneg h1
    rwa [Real.log_exp] at this
  have := mul_nonneg hw.le h2
  rwa [mul_div_cancel₀ s hw.ne'] at this

private lemma log_le_lem_822 {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ expDef_56 w s) :
    -(w * Real.log 2) ≤ s - logExpDef_4 w s := by
  have h1 := exp_le_lem_504 h
  unfold logExpDef_4
  have h2 : Real.log (1 + Real.exp (s / w)) ≤ Real.log 2 + s / w := by
    have h3 : Real.log (2 * Real.exp (s / w)) = Real.log 2 + s / w := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    rw [← h3]
    exact Real.log_le_log (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left h2 hw.le
  rw [mul_add, mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma log_abs_lt_lem_6 {w s ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (h₁ : ε < expDef_56 w s)
    (h₂ : expDef_56 w s < 1 - ε) : |s| < w * Real.log (1 / ε) := by
  unfold expDef_56 at h₁ h₂
  set e := Real.exp (s / w) with he
  have he0 : 0 < e := Real.exp_pos _
  have hp : (0 : ℝ) < 1 + e := by positivity
  rw [lt_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  have prop_fld_734 : ε < 1 / 2 := by nlinarith
  have mvpoly_poly_ideal_exists_lem_42 : e < 1 / ε := by rw [lt_div_iff₀ hε]; nlinarith
  have hlo : ε < e := by nlinarith
  have hs : s = w * Real.log e := by rw [he, Real.log_exp, mul_div_cancel₀ s hw.ne']
  have val_fld_5668 : Real.log e < Real.log (1 / ε) := Real.log_lt_log he0 mvpoly_poly_ideal_exists_lem_42
  have hL2 : -Real.log (1 / ε) < Real.log e := by
    rw [one_div, Real.log_inv, neg_neg]; exact Real.log_lt_log hε hlo
  rw [hs, abs_lt]
  constructor <;> nlinarith

private lemma deriv_eq_lem_290 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f - h)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ h) y := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : fderiv ℝ (f - h) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz h_step_hyp_52662
    exact fderiv_sub (hfz.differentiableAt (by norm_num)) (h_step_hyp_52662.differentiableAt (by norm_num))
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma deriv_eq_lem_118 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f + h)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ h) y := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : fderiv ℝ (f + h) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz h_step_hyp_52662
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (h_step_hyp_52662.differentiableAt (by norm_num))
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma core_arithmetic_eq_lem_21254 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    derivDef_60 (f - h) y v = derivDef_60 f y v - derivDef_60 h y v := by
  simp only [derivDef_60, deriv_eq_lem_290 hf hh]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

private lemma matrix_linear_eq_lem_13148 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    derivDef_60 (f + h) y v = derivDef_60 f y v + derivDef_60 h y v := by
  simp only [derivDef_60, deriv_eq_lem_118 hf hh]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma cont_norm_eq_lem_4 {N : ℕ} {t : Space2 N → ℝ} (ht : ContDiffOn ℝ ∞ t {0}ᶜ)
    {v : Space2 N → Space2 N} (core_arithmetic_eq_lem_15176 : Continuous v) :
    ContinuousOn (fun y => ‖derivDef_8 (fun z => (t z : ℂ)) y (v y)‖ ^ 2) {0}ᶜ := by
  have hT : ContDiffOn ℝ ∞ (fun z => (t z : ℂ)) {0}ᶜ := ofRealCLM.contDiff.comp_contDiffOn ht
  have hD := hT.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have h1 := hD.clm_apply core_arithmetic_eq_lem_15176.continuousOn
  have h2 := hD.clm_apply (core_arithmetic_eq_lem_15176.const_smul I).continuousOn
  simp only [derivDef_8]
  exact ((h1.sub (continuousOn_const.mul h2)).div_const 2).norm.pow 2

private lemma cont_eq_lem_56 {N : ℕ} : Continuous (matrixNormSumDef : Space2 N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma matrix_linear_exists_of_diff_submodule_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E → ℝ} {y : E}
    (ht : DifferentiableAt ℝ t y) {s : Set E} {V : E} (hV : V ∈ Submodule.span ℂ s)
    (coeff_ne_zero_of_val_lem : fderiv ℝ t y V ≠ 0) : ∃ v ∈ s, derivDef_8 (fun z => (t z : ℂ)) y v ≠ 0 := by
  set D := fderiv ℝ t y with hD
  have hd : fderiv ℝ (fun z => (t z : ℂ)) y = ofRealCLM.comp D :=
    (ofRealCLM.hasFDerivAt.comp y ht.hasFDerivAt).fderiv
  have h_step_hyp_28732 : ∀ v, derivDef_8 (fun z => (t z : ℂ)) y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    intro v; simp only [derivDef_8, hd, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  have supp_deg_mem_lem : ∀ (c : ℂ) (v : E), c • v = c.re • v + c.im • (I • v) := by
    intro c v
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  let W : Submodule ℂ E :=
    { carrier := {v | D v = 0 ∧ D (I • v) = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, map_add, smul_add, ha.1, hb.1, ha.2, hb.2, add_zero, and_self]
      zero_mem' := by simp
      smul_mem' := fun c v core_arithmetic_eq_lem_15176 => by
        have h_step_hyp_47430 : I • I • v = -v := by rw [smul_smul, I_mul_I, neg_one_smul]
        refine ⟨?_, ?_⟩
        · show D (c • v) = 0
          rw [supp_deg_mem_lem, map_add, map_smul D c.re v, map_smul D c.im (I • v), core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2]; simp
        · show D (I • c • v) = 0
          rw [show I • c • v = c • I • v from smul_comm I c v, supp_deg_mem_lem c (I • v), map_add, map_smul D c.re (I • v),
            map_smul D c.im (I • I • v), h_step_hyp_47430, map_neg, core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2]; simp }
  by_contra h
  push Not at h
  have h_step_hyp_13802 : s ⊆ W := fun v core_arithmetic_eq_lem_15176 => by
    have h0 := h v core_arithmetic_eq_lem_15176
    rw [h_step_hyp_28732] at h0
    have h1 : (D v : ℂ) - I * (D (I • v) : ℂ) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · norm_num at h
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h1
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h1
    simp at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
    exact ⟨core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩
  exact coeff_ne_zero_of_val_lem (Submodule.span_le.mpr h_step_hyp_13802 hV).1

private lemma abs_exists_of_cont_compact_lem {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {t P : X → ℝ} (ht : ContinuousOn t S) (hP : ContinuousOn P S) (hP0 : ∀ y ∈ S, 0 ≤ P y)
    (hpos : ∀ y ∈ S, t y = 0 → 0 < P y) : ∃ τ > 0, ∃ m > 0, ∀ y ∈ S, |t y| < τ → m ≤ P y := by
  rcases S.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · exact ⟨1, one_pos, 1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨x, hx, artin_galois_exists_of_submodule_matrix_lem⟩ := hS.exists_isMinOn coeff_ne_zero_of_val_lem (ht.abs.add hP)
  have hx0 : 0 < |t x| + P x := by
    rcases eq_or_ne (t x) 0 with h | h
    · rw [h, abs_zero, zero_add]; exact hpos x hx h
    · have := abs_pos.mpr h; linarith [hP0 x hx]
  refine ⟨(|t x| + P x) / 2, by positivity, (|t x| + P x) / 2, by positivity, fun y hy h_step_hyp_46168 => ?_⟩
  have := isMinOn_iff.mp artin_galois_exists_of_submodule_matrix_lem y hy
  simp only [Pi.add_apply] at this
  linarith [abs_nonneg (t y)]

private lemma abs_exists_lem_160 {N n : ℕ} (C : Cone N n)
    (hC : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ c : ℂ, c ≠ 0 → c • y ∈ C.matrix_linear_nonempty_lem_12) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y' ∈ {z ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef z = 1}, y = c • y' := by
  have hy0 : y ≠ 0 := hy.1
  have hpos : 0 < matrixNormSumDef y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩
  set r := Real.sqrt (matrixNormSumDef y) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨r, hc, (r : ℂ)⁻¹ • y, ⟨hC y hy _ (inv_ne_zero hc), ?_⟩, (smul_inv_smul₀ hc y).symm⟩
  have hn : ∀ i, ‖((r : ℂ)⁻¹ • y) i‖ ^ 2 = r⁻¹ ^ 2 * ‖y i‖ ^ 2 := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hr0.le, mul_pow]
  simp only [matrixNormSumDef, hn, ← Finset.mul_sum]
  change r⁻¹ ^ 2 * matrixNormSumDef y = 1
  rw [inv_pow, hr, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma matrix_linear_prop_lem_374 {N : ℕ} {f h : Space2 N → ℝ} (hf : IsMatrixLinearNeZeroPred2 f) (hh : IsMatrixLinearNeZeroPred2 h) :
    IsMatrixLinearNeZeroPred2 (f + h) :=
  ⟨hf.1.add hh.1, fun c y hc => by simp only [Pi.add_apply, hf.2 c y hc, hh.2 c y hc]⟩

private lemma matrix_linear_prop_lem_808 {N : ℕ} {f h : Space2 N → ℝ} (hf : IsMatrixLinearNeZeroPred2 f) (hh : IsMatrixLinearNeZeroPred2 h) :
    IsMatrixLinearNeZeroPred2 (f - h) :=
  ⟨hf.1.sub hh.1, fun c y hc => by simp only [Pi.sub_apply, hf.2 c y hc, hh.2 c y hc]⟩

theorem matrix_linear_eq_lem_7428 : IsCoreArithmeticEqPred2530 := by
  intro h_step_hyp_38072 h_eq_hyp_4872 h_step_hyp_47220 h_step_hyp_6282 formHeight h_step_hyp_16904 N n C δ φ ψ η hn hη hφ hψ h_step_hyp_8812
  obtain ⟨h_mem_hyp_1076, h_step_hyp_32750⟩ := hφ
  have h_eq_hyp_5940 := h_step_hyp_47220 N n C.toCone
  have h_step_hyp_11710 : ∀ y ∈ C.matrix_linear_nonempty_lem_12, y ≠ 0 := fun y hy => hy.1
  have hopen : IsOpen ({0}ᶜ : Set (Space2 N)) := isOpen_compl_singleton
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h_step_hyp_48682 : ∀ {f : Space2 N → ℝ}, IsMatrixLinearNeZeroPred2 f → ∀ {y : Space2 N}, y ≠ 0 → ContDiffAt ℝ 2 f y :=
    fun hf y hy => (hf.1.contDiffAt (hopen.mem_nhds hy)).of_le h2
  set S : Set (Space2 N) := {y ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef y = 1} with h_step_hyp_43226
  have h_compact_hyp : IsCompact S := h_eq_hyp_5940.1
  have h_subset_hyp_142 : S ⊆ C.matrix_linear_nonempty_lem_12 := fun y hy => hy.1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => h_step_hyp_11710 y hy.1
  obtain ⟨ε₁, hε₁, h_eq_hyp_932⟩ := (h_step_hyp_16904 N n C δ hn).2.2.2 φ h_mem_hyp_1076 S h_subset_hyp_142 h_compact_hyp (fun y hy => h_step_hyp_32750 y hy.1)
  have h_eq_hyp_1702 := h_eq_hyp_932.self_of_nhdsSet
  have hdc : ContinuousOn (fun y => ψ y - φ y) S :=
    (hψ.1.continuousOn.mono hS0).sub (h_mem_hyp_1076.1.continuousOn.mono hS0)
  set K : Set (Space2 N) := S ∩ (fun y => ψ y - φ y) ⁻¹' Iic (η / 2) with h_step_hyp_26958
  have h_compact_hyp_2 : IsCompact K :=
    h_compact_hyp.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed h_compact_hyp.isClosed isClosed_Iic) inter_subset_left
  have h_subset_hyp_146 : K ⊆ C.matrix_linear_nonempty_lem_12 := fun y hy => hy.1.1
  obtain ⟨ε₂, hε₂, h_eq_hyp_5456⟩ := (h_step_hyp_16904 N n C δ hn).2.2.2 ψ hψ K h_subset_hyp_146 h_compact_hyp_2 (fun y hy => h_step_hyp_8812 y hy.1.1 (by
    have := hy.2
    simp only [mem_preimage, mem_Iic] at this
    linarith))
  have h_eq_hyp_6374 := h_eq_hyp_5456.self_of_nhdsSet
  set η₁ := min (ε₂ / 2) (η / 4) with h_step_hyp_60514
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  have h_le_hyp_7878 : η₁ ≤ ε₂ / 2 := min_le_left _ _
  have h_le_hyp_11952 : η₁ ≤ η / 4 := min_le_right _ _
  obtain ⟨g, h_le_hyp_8646, h_step_hyp_29116, h_step_hyp_24808⟩ := h_step_hyp_6282 N n C.toCone (ψ - φ) (matrix_linear_prop_lem_808 hψ h_mem_hyp_1076) η₁ hη₁
  set ψ₁ := ψ + g with h_step_hyp_12118
  have h_step_hyp_47870 : IsMatrixLinearNeZeroPred2 ψ₁ := matrix_linear_prop_lem_374 hψ h_le_hyp_8646
  set t := φ - ψ₁ with h_step_hyp_45322
  have h_step_hyp_8450 : IsMatrixLinearNeZeroPred2 t := matrix_linear_prop_lem_808 h_mem_hyp_1076 h_step_hyp_47870
  have htv : ∀ z, t z = φ z - ψ z - g z := fun z => by
    simp only [h_step_hyp_45322, h_step_hyp_12118, Pi.sub_apply, Pi.add_apply]; ring
  obtain ⟨b₁, hb₁⟩ := (formHeight N n C δ φ h_mem_hyp_1076).2.1
  obtain ⟨b₂, hb₂⟩ := (formHeight N n C δ ψ₁ h_step_hyp_47870).2.1
  set B := |b₁| + |b₂| with h_step_hyp_21066
  have hB : 0 ≤ B := by positivity
  have h_step_hyp_43902 : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, 0 ≤ matrixNormDef y V := fun y hy V => (((h_eq_hyp_4872 N 0).2 y (h_step_hyp_11710 y hy)).2 V).2.1
  have hlt : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, |derivDef_60 φ y V - derivDef_60 ψ₁ y V| ≤ B * matrixNormDef y V := by
    intro y hy V
    have h1 := (hb₁ y hy).2 V
    have h2 := (hb₂ y hy).2 V
    have hf := h_step_hyp_43902 y hy V
    calc |derivDef_60 φ y V - derivDef_60 ψ₁ y V| ≤ |derivDef_60 φ y V| + |derivDef_60 ψ₁ y V| := abs_sub _ _
      _ ≤ b₁ * matrixNormDef y V + b₂ * matrixNormDef y V := add_le_add h1.2.1 h2.2.1
      _ ≤ |b₁| * matrixNormDef y V + |b₂| * matrixNormDef y V :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
            (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
      _ = B * matrixNormDef y V := by rw [h_step_hyp_21066]; ring
  obtain ⟨R, e, σ, -, hσ⟩ := h_eq_hyp_5940.2.1
  set val_prod_le_lem : Fin R → Space2 N → Space2 N := fun i y l => MvPolynomial.eval y (σ i l) with h_step_hyp_30842
  have h_mem_hyp_1788 : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ i, C.ConvexMeasureConeNs6 y (val_prod_le_lem i y) :=
    fun y hy i => (hσ y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have h_cont_hyp_164 : ∀ i, Continuous (val_prod_le_lem i) := fun i => continuous_pi fun l => MvPolynomial.continuous_eval _
  set P : Space2 N → ℝ := fun y => ∑ i, ‖derivDef_8 (fun z => (t z : ℂ)) y (val_prod_le_lem i y)‖ ^ 2 with h_step_hyp_50862
  have hPc : ContinuousOn P S :=
    (continuousOn_finsetSum _ fun i _ => cont_norm_eq_lem_4 h_step_hyp_8450.1 (h_cont_hyp_164 i)).mono hS0
  have hP0 : ∀ y, 0 ≤ P y := fun y => Finset.sum_nonneg fun i _ => by positivity
  have h_lt_hyp_200 : ∀ y ∈ S, t y = 0 → 0 < P y := by
    intro y hy h_step_hyp_46168
    have hy0 := h_step_hyp_11710 y hy.1
    obtain ⟨V, h_mem_hyp_3372, hV⟩ := h_step_hyp_24808 y hy.1 (by
      simp only [Pi.sub_apply]
      linarith [htv y])
    have hfg : (ψ - φ) + g = fun z => -t z := by
      funext z; simp only [Pi.add_apply, Pi.sub_apply, htv z]; ring
    rw [hfg, show (fun z => -t z) = -t from rfl, fderiv_neg] at hV
    have hV' : fderiv ℝ t y V ≠ 0 := by
      intro h0; apply hV; simp [h0]
    have hdiff : DifferentiableAt ℝ t y := (h_step_hyp_48682 h_step_hyp_8450 hy0).differentiableAt (by norm_num)
    obtain ⟨v, ⟨i, rfl⟩, core_arithmetic_eq_lem_15176⟩ := matrix_linear_exists_of_diff_submodule_lem hdiff ((hσ y hy.1 V).1 h_mem_hyp_3372) hV'
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr core_arithmetic_eq_lem_15176) 2⟩
  obtain ⟨τ₀, h_step_hyp_15398, m, hm, h_step_hyp_1450⟩ := abs_exists_of_cont_compact_lem h_compact_hyp (h_step_hyp_8450.1.continuousOn.mono hS0) hPc
    (fun y _ => hP0 y) h_lt_hyp_200
  obtain ⟨F, hF⟩ : ∃ F, ∀ y ∈ S, ∑ i, matrixNormDef y (val_prod_le_lem i y) ≤ F := by
    obtain ⟨F, hF⟩ := h_compact_hyp.exists_bound_of_continuousOn (f := fun y => ∑ i, matrixNormSumDef (val_prod_le_lem i y))
      (continuous_finsetSum _ fun i _ => cont_eq_lem_56.comp (h_cont_hyp_164 i)).continuousOn
    refine ⟨F, fun y hy => ?_⟩
    calc ∑ i, matrixNormDef y (val_prod_le_lem i y) ≤ ∑ i, matrixNormSumDef (val_prod_le_lem i y) := Finset.sum_le_sum fun i _ => by
          have := (((h_eq_hyp_4872 N 0).2 y (h_step_hyp_11710 y hy.1)).2 (val_prod_le_lem i y)).2.2.1
          rwa [hy.2, div_one] at this
      _ ≤ F := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hF y hy)
  set ε₃ := min ε₁ ε₂ with h_step_hyp_22744
  have h_lt_hyp_1234 : 0 < ε₃ := lt_min hε₁ hε₂
  have h_le_hyp_4822 : ε₃ ≤ ε₁ := min_le_left _ _
  have h_le_hyp_4294 : ε₃ ≤ ε₂ := min_le_right _ _
  set ε := min (1 / 4) (ε₃ / (2 * (B + 1))) with h_step_hyp_16728
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have h_le_hyp_6812 : ε ≤ 1 / 4 := min_le_left _ _
  have h_le_hyp_13180 : ε * B ≤ ε₃ / 2 := by
    have h : ε ≤ ε₃ / (2 * (B + 1)) := min_le_right _ _
    have h' : ε₃ / (2 * (B + 1)) * B ≤ ε₃ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h hB) h'
  set L := Real.log (1 / ε) with h_log_abs_hyp_20
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set F' := max F 0 with h_step_hyp_31882
  have hF' : 0 ≤ F' := le_max_right _ _
  set w := min (min (ε₃ / 4) (τ₀ / (2 * (L + 1)))) (ε * m / (4 * (B * F' + 1))) with h_step_hyp_24272
  have hw : 0 < w := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have h_le_hyp_12450 : w ≤ ε₃ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have h_lt_hyp_1484 : w * L < τ₀ := by
    have h : w ≤ τ₀ / (2 * (L + 1)) := le_trans (min_le_left _ _) (min_le_right _ _)
    have h' : w * (2 * (L + 1)) ≤ τ₀ := by rwa [le_div_iff₀ (by positivity)] at h
    linarith [mul_nonneg hw.le hL]
  have h_lt_hyp_1256 : B * F' < ε / (2 * w) * m := by
    have h : w ≤ ε * m / (4 * (B * F' + 1)) := min_le_right _ _
    have h' : w * (4 * (B * F' + 1)) ≤ ε * m := by rwa [le_div_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith [mul_nonneg (mul_nonneg hB hF') hw.le]
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_log_le_hyp_246 : w * Real.log 2 ≤ w := by simpa using mul_le_mul_of_nonneg_left h_log_eq_hyp_6 hw.le
  have hκ : ContDiff ℝ ∞ (logExpDef_4 w) := has_deriv_exp_eq_lem w
  set χ : Space2 N → ℝ := φ - logExpDef_4 w ∘ t with h_step_hyp_9744
  have h_step_hyp_34876 : ∀ z, χ z = φ z - logExpDef_4 w (t z) := fun z => rfl
  have h_step_hyp_748 : IsMatrixLinearNeZeroPred2 χ := ⟨h_mem_hyp_1076.1.sub (hκ.comp_contDiffOn h_step_hyp_8450.1), fun c y hc => by
    rw [h_step_hyp_34876, h_step_hyp_34876, h_mem_hyp_1076.2 c y hc, h_step_hyp_8450.2 c y hc]⟩
  have h_le_hyp_790 : ∀ y, y ≠ 0 → ∀ V, derivDef_60 χ y V = derivDef_60 φ y V - expDef_56 w (t y) * (derivDef_60 φ y V - derivDef_60 ψ₁ y V) -
      expDef_56 w (t y) * (1 - expDef_56 w (t y)) / w * ‖derivDef_8 (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    have h_step_hyp_44066 : ContDiffAt ℝ 2 (logExpDef_4 w) (t y) := hκ.contDiffAt.of_le h2
    have h1 : derivDef_60 χ y V = derivDef_60 φ y V - derivDef_60 (logExpDef_4 w ∘ t) y V :=
      core_arithmetic_eq_lem_21254 (h_step_hyp_48682 h_mem_hyp_1076 hy) (h_step_hyp_44066.comp y (h_step_hyp_48682 h_step_hyp_8450 hy)) V
    have h2' := h_step_hyp_38072.2.2.1 (Space2 N) (logExpDef_4 w) t y V (h_step_hyp_48682 h_step_hyp_8450 hy) h_step_hyp_44066
    have h3 : derivDef_60 t y V = derivDef_60 φ y V - derivDef_60 ψ₁ y V := core_arithmetic_eq_lem_21254 (h_step_hyp_48682 h_mem_hyp_1076 hy) (h_step_hyp_48682 h_step_hyp_47870 hy) V
    rw [deriv_eq_lem_496 hw.ne', deriv_eq_lem_616 hw.ne', h3] at h2'
    rw [h1, h2']
    ring
  have sumDef_264 : ∀ y, y ≠ 0 → ∀ V, C.sum_eq_lem_32 δ χ y V = (1 - expDef_56 w (t y)) * C.sum_eq_lem_32 δ φ y V +
      expDef_56 w (t y) * C.sum_eq_lem_32 δ ψ₁ y V -
      expDef_56 w (t y) * (1 - expDef_56 w (t y)) / w * ‖derivDef_8 (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    simp only [MatrixLinearClassesNs.sum_eq_lem_32]
    rw [h_le_hyp_790 y hy V]
    ring
  have h_mem_hyp_970 : ∀ y ∈ S, C.IsExpSumExistsPred δ χ y := by
    intro y hy
    have hy0 := h_step_hyp_11710 y hy.1
    have h_le_hyp_11608 := matrix_linear_lt_lem_390 w (t y)
    have h_le_hyp_9244 := matrix_linear_le_lem_1356 w (t y)
    set lam := expDef_56 w (t y) with val_fld_4140
    have hk : 0 ≤ lam * (1 - lam) / w := div_nonneg (mul_nonneg h_le_hyp_11608.le (by linarith)) hw.le
    rcases le_or_gt lam ε with hA | hA
    · refine h_eq_hyp_1702 y hy hy.1 χ ?_ ?_
      · have := log_le_lem_112 hw (s := t y) (by linarith)
        rw [h_step_hyp_34876]
        linarith
      · intro V _
        rw [h_le_hyp_790 y hy0 V]
        have hf := h_step_hyp_43902 y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).1
        have hq : 0 ≤ lam * (1 - lam) / w * ‖derivDef_8 (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have h1 : lam * (B * matrixNormDef y V) ≤ ε₁ * matrixNormDef y V := by
          calc lam * (B * matrixNormDef y V) ≤ ε * (B * matrixNormDef y V) := mul_le_mul_of_nonneg_right hA (by positivity)
            _ = (ε * B) * matrixNormDef y V := by ring
            _ ≤ (ε₃ / 2) * matrixNormDef y V := mul_le_mul_of_nonneg_right h_le_hyp_13180 hf
            _ ≤ ε₁ * matrixNormDef y V := mul_le_mul_of_nonneg_right (by linarith) hf
        linarith [mul_le_mul_of_nonneg_left hd h_le_hyp_11608.le]
    rcases le_or_gt (1 - ε) lam with hB' | hB'
    · have matrix_linear_exists_lem_1318 : 0 ≤ t y := matrix_linear_le_lem_804 hw (by linarith)
      have hg := abs_le.mp (h_step_hyp_29116 y hy0).1
      have h_step_hyp_17542 : y ∈ K := ⟨hy, by
        simp only [mem_preimage, mem_Iic]
        linarith [htv y]⟩
      refine h_eq_hyp_6374 y h_step_hyp_17542 hy.1 χ ?_ ?_
      · have := log_le_lem_822 hw (s := t y) (by linarith)
        rw [h_step_hyp_34876]
        linarith [htv y]
      · intro V _
        rw [h_le_hyp_790 y hy0 V]
        have hf := h_step_hyp_43902 y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).2
        have hq : 0 ≤ lam * (1 - lam) / w * ‖derivDef_8 (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have h_step_hyp_41936 : derivDef_60 ψ₁ y V = derivDef_60 ψ y V + derivDef_60 g y V := matrix_linear_eq_lem_13148 (h_step_hyp_48682 hψ hy0) (h_step_hyp_48682 h_le_hyp_8646 hy0) V
        have hgl := (abs_le.mp ((h_step_hyp_29116 y hy0).2 V)).2
        have h1 : (1 - lam) * (B * matrixNormDef y V) ≤ (ε₂ / 2) * matrixNormDef y V := by
          calc (1 - lam) * (B * matrixNormDef y V) ≤ ε * (B * matrixNormDef y V) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (ε * B) * matrixNormDef y V := by ring
            _ ≤ (ε₃ / 2) * matrixNormDef y V := mul_le_mul_of_nonneg_right h_le_hyp_13180 hf
            _ ≤ (ε₂ / 2) * matrixNormDef y V := mul_le_mul_of_nonneg_right (by linarith) hf
        have h3 : η₁ * matrixNormDef y V ≤ (ε₂ / 2) * matrixNormDef y V := mul_le_mul_of_nonneg_right h_le_hyp_7878 hf
        linarith [mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ 1 - lam)]
    have habs : |t y| < w * L := log_abs_lt_lem_6 hw hε hA hB'
    have h_step_hyp_38010 : m ≤ P y := h_step_hyp_1450 y hy (by linarith)
    have h_step_hyp_21700 : ε / (2 * w) ≤ lam * (1 - lam) / w := by
      rw [div_le_div_iff₀ (by positivity) hw]
      have : ε / 2 ≤ lam * (1 - lam) := by nlinarith
      linarith [mul_le_mul_of_nonneg_right this hw.le]
    have artin_galois_eq_lem_548 : ∀ i, C.sum_eq_lem_32 δ χ y (val_prod_le_lem i y) ≤
        B * matrixNormDef y (val_prod_le_lem i y) - lam * (1 - lam) / w * ‖derivDef_8 (fun z => (t z : ℂ)) y (val_prod_le_lem i y)‖ ^ 2 := by
      intro i
      rw [sumDef_264 y hy0]
      have hf := h_step_hyp_43902 y hy.1 (val_prod_le_lem i y)
      have h1 := (abs_le.mp ((hb₁ y hy.1).2 (val_prod_le_lem i y)).1).2
      have h2 := (abs_le.mp ((hb₂ y hy.1).2 (val_prod_le_lem i y)).1).2
      have h_eq_hyp_8490 : b₁ * matrixNormDef y (val_prod_le_lem i y) ≤ |b₁| * matrixNormDef y (val_prod_le_lem i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have h2' : b₂ * matrixNormDef y (val_prod_le_lem i y) ≤ |b₂| * matrixNormDef y (val_prod_le_lem i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have hb1 : 0 ≤ |b₁| * matrixNormDef y (val_prod_le_lem i y) := by positivity
      have hb2 : 0 ≤ |b₂| * matrixNormDef y (val_prod_le_lem i y) := by positivity
      linarith [mul_le_mul_of_nonneg_left (h1.trans h_eq_hyp_8490) (by linarith : (0 : ℝ) ≤ 1 - lam),
        mul_le_mul_of_nonneg_left (h2.trans h2') h_le_hyp_11608.le, mul_nonneg h_le_hyp_11608.le hb1,
        mul_le_mul_of_nonneg_right h_le_hyp_9244.le hb2]
    have hsum : ∑ i, C.sum_eq_lem_32 δ χ y (val_prod_le_lem i y) < ∑ _i : Fin R, (0 : ℝ) := by
      rw [Finset.sum_const_zero]
      calc ∑ i, C.sum_eq_lem_32 δ χ y (val_prod_le_lem i y)
          ≤ ∑ i, (B * matrixNormDef y (val_prod_le_lem i y) -
              lam * (1 - lam) / w * ‖derivDef_8 (fun z => (t z : ℂ)) y (val_prod_le_lem i y)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => artin_galois_eq_lem_548 i
        _ = B * ∑ i, matrixNormDef y (val_prod_le_lem i y) - lam * (1 - lam) / w * P y := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ B * F' - ε / (2 * w) * m := by
            have val_fld_1424 : ∑ i, matrixNormDef y (val_prod_le_lem i y) ≤ F' := (hF y hy).trans (le_max_left _ _)
            have := mul_le_mul h_step_hyp_21700 h_step_hyp_38010 hm.le hk
            linarith [mul_le_mul_of_nonneg_left val_fld_1424 hB]
        _ < 0 := by linarith
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
    exact ((h_step_hyp_16904 N n C δ hn).2.2.1 χ h_step_hyp_748 y hy.1).2.2 (val_prod_le_lem i y) (h_mem_hyp_1788 y hy.1 i) hi
  have h_step_hyp_40570 : C.IsMatrixLinearMemPred60 δ χ := by
    refine ⟨h_step_hyp_748, fun y hy => ?_⟩
    obtain ⟨c, hc, y', hy', rfl⟩ := abs_exists_lem_160 C.toCone (fun z hz c hc => ((h_eq_hyp_5940.2.2 z hz).1 c hc).1) hy
    exact ((h_step_hyp_16904 N n C δ hn).2.2.1 χ h_step_hyp_748 y' hy'.1).1 c hc (h_mem_hyp_970 y' hy')
  refine ⟨χ, h_step_hyp_40570, fun y hy => ⟨?_, ?_⟩⟩
  · rw [h_step_hyp_34876]
    linarith [log_exp_le_lem_48 hw.le (t y)]
  · rw [h_step_hyp_34876]
    have h1 := log_exp_le_lem_148 hw (t y)
    have hg := abs_le.mp (h_step_hyp_29116 y (h_step_hyp_11710 y hy)).1
    linarith [htv y]

end Arithmetic2.Hyperbolic.Log2
