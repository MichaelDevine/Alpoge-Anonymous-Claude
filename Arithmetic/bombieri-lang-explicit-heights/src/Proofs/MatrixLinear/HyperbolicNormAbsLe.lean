import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs804DiffEventually
import Proofs.MatrixLinear.MatrixLinearNs1708NormEqMatrix
import Proofs.MatrixLinear.MatrixLinearNs378MatrixDetEq

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic

open CoreArithmeticNs804 MatrixLinearNs1708 MatrixLinearNs378

private theorem norm_abs_le_of_matrix_lem_6 {k : ℕ} (M : Fin k → Fin k → ℂ) (l : Space2 k) :
    |convexMeasureDef_116 (Matrix.of M) l| ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by
  unfold convexMeasureDef_116
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  calc ‖∑ i, star (l i) * ∑ j, M i j * l j‖ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ‖l‖ * (‖M‖ * ‖l‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star, ← Finset.mul_sum]
        gcongr
        · exact norm_le_pi_norm l i
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]
          gcongr
          · exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
          · exact norm_le_pi_norm l j
    _ = (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem norm_le_lem_1186 {k : ℕ} (W : Space2 k) : ‖W‖ ^ 2 ≤ matrixNormSumDef W := by
  have h0 : 0 ≤ matrixNormSumDef W := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖W‖ ≤ Real.sqrt (matrixNormSumDef W) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖W i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  calc ‖W‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef W) ^ 2 := by gcongr
    _ = matrixNormSumDef W := Real.sq_sqrt h0

private theorem matrix_linear_le_lem_1274 {α : Type*} [TopologicalSpace α] {K : Set α} {f : α → ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) : ∃ m > 0, ∀ x ∈ K, m ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x₀, hx₀, artin_galois_exists_of_submodule_matrix_lem⟩ := hK.exists_isMinOn coeff_ne_zero_of_val_lem hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => artin_galois_exists_of_submodule_matrix_lem hx⟩

private theorem matrix_linear_exists_of_compact_lem {N : ℕ} {S : Set (Space2 N)} (hS : IsCompact S) :
    ∃ D ≥ 0, ∀ s ∈ S, matrixNormSumDef s ≤ D := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (cont_eq_lem_50 (n := 0)).continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs => ((le_abs_self _).trans (hC s hs)).trans (le_max_left _ _)⟩

private theorem core_arithmetic_ne_zero_lem_284 {k : ℕ} (x : Space2 k) : star x ⬝ᵥ x = (matrixNormSumDef x : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', matrixNormSumDef]
  push_cast
  rfl

private theorem matrix_linear_eq_lem_7844 {k : ℕ} (w : Space2 k) {f : ℂ → Space2 k} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun t => star w ⬝ᵥ f t) z := by
  simp only [dotProduct]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (((ContinuousLinearMap.proj i : Space2 k →L[ℂ] ℂ).analyticAt _).comp hf)

private theorem has_deriv_eq_lem_88 {k : ℕ} (w : Space2 k) {f : ℂ → Space2 k} {f' : Space2 k} {z : ℂ}
    (hf : HasDerivAt f f' z) : HasDerivAt (fun t => star w ⬝ᵥ f t) (star w ⬝ᵥ f') z := by
  simp only [dotProduct]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hf i).const_mul _

private def contDef {k : ℕ} (l : Space2 k) : (Fin k → Fin k → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => convexMeasureDef_116 (Matrix.of M) l
      map_add' := fun M M' => by
        simp only [convexMeasureDef_116]
        rw [show Matrix.of (M + M') = Matrix.of M + Matrix.of M' from rfl, Matrix.add_mulVec, dotProduct_add,
          Complex.add_re]
      map_smul' := fun r M => by
        simp only [convexMeasureDef_116, RingHom.id_apply]
        rw [show Matrix.of (r • M) = r • Matrix.of M from rfl]
        rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul] }

private theorem matrix_eq_lem_1792 {k : ℕ} (l : Space2 k) (M : Fin k → Fin k → ℂ) :
    contDef l M = convexMeasureDef_116 (Matrix.of M) l := rfl

private theorem norm_le_lem_752 {k : ℕ} (l : Space2 k) :
    ‖contDef l‖ ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M => by
    rw [Real.norm_eq_abs, matrix_eq_lem_1792]; exact norm_abs_le_of_matrix_lem_6 M l

private theorem matrix_log_ne_zero_of_compact_lem (hL : IsMatrixExistsPred148) {N R : ℕ} {c : Space2 N → Fin R → Fin R → ℂ}
    {S : Set (Space2 N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ) (hS : IsCompact S) (h0 : (0 : Space2 N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) :
    ∃ M ≥ 0, ∀ s ∈ S, ∀ l : Space2 R, l ≠ 0 →
      ContDiffAt ℝ 2 (fun y => Real.log (convexMeasureDef_116 (Matrix.of (c y))⁻¹ l)) s ∧
      ∀ W, derivDef_60 (fun y => Real.log (convexMeasureDef_116 (Matrix.of (c y))⁻¹ l)) s W ≤ M * matrixNormSumDef W := by
  classical
  let U : Set (Space2 N) := {0}ᶜ ∩ (fun y => (Matrix.of (c y)).det) ⁻¹' {0}ᶜ
  have hU : IsOpen U :=
    (matrix_det_eq_lem_242 hc).continuousOn.isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
  have hSU : S ⊆ U := fun y hy => ⟨fun h => h0 (h ▸ hy), (hpos y hy).det_pos.ne'⟩
  let PolynomialRingsNs1632 : Space2 N → Fin R → Fin R → ℂ := fun y i j => (Matrix.of (c y))⁻¹ i j
  have hD : ContDiffOn ℝ ∞ PolynomialRingsNs1632 U := matrix_eq_of_det_lem (hc.mono fun y hy => hy.1) fun y hy => hy.2
  have h_mem_hyp_750 : ∀ y ∈ U, ContDiffAt ℝ ∞ PolynomialRingsNs1632 y := fun y hy => hD.contDiffAt (hU.mem_nhds hy)
  have val_fld_5152 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ PolynomialRingsNs1632) y) U :=
    (hD.fderiv_of_isOpen hU (m := 1) (by norm_cast)).continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (val_fld_5152.mono hSU)
  have hcont : ContinuousOn (fun p : Space2 N × Space2 R => convexMeasureDef_116 (Matrix.of (PolynomialRingsNs1632 p.1)) p.2)
      (S ×ˢ sphere (0 : Space2 R) 1) := fun p hp =>
    (matrix_linear_eq_of_matrix_lem_1338 (n := 0) (((h_mem_hyp_750 p.1 (hSU hp.1)).of_le (by norm_cast)).comp p
      contDiffAt_fst) contDiffAt_snd).continuousAt.continuousWithinAt
  obtain ⟨m, hm, h_step_hyp_34698⟩ := matrix_linear_le_lem_1274 (hS.prod (isCompact_sphere 0 1)) hcont fun p hp =>
    matrix_linear_lt_of_matrix_lem_14 (hpos p.1 hp.1).inv (by
      intro h; have := hp.2; rw [mem_sphere_zero_iff_norm, h, norm_zero] at this; exact zero_ne_one this)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ s ∈ S, ∀ l : Space2 R, l ≠ 0 → m * ‖l‖ ^ 2 ≤ convexMeasureDef_116 (Matrix.of (PolynomialRingsNs1632 s)) l := by
    intro s hs l hl
    have hn : 0 < ‖l‖ := norm_pos_iff.2 hl
    have hu : ((‖l‖⁻¹ : ℝ) : ℂ) • l ∈ sphere (0 : Space2 R) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    have hl' : l = ((‖l‖ : ℝ) : ℂ) • ((‖l‖⁻¹ : ℝ) : ℂ) • l := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
    have := h_step_hyp_34698 (s, _) ⟨hs, hu⟩
    rw [hl', norm_eq_of_matrix_lem_16, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, ← hl']
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨(R : ℝ) ^ 2 * max B 0 / m, by positivity, fun s hs l hl => ?_⟩
  let p : Space2 N → ℝ := fun y => contDef l (PolynomialRingsNs1632 y)
  have hDs : ContDiffAt ℝ 2 PolynomialRingsNs1632 s := (h_mem_hyp_750 s (hSU hs)).of_le (by norm_cast)
  have hp2 : ContDiffAt ℝ 2 p s := (contDef l).contDiff.contDiffAt.comp s hDs
  have hps : 0 < p s := matrix_linear_lt_of_matrix_lem_14 (hpos s hs).inv hl
  have diff_on_diff_exists_lem_8 : ContDiffAt ℝ 2 Real.log (p s) := Real.contDiffAt_log.2 hps.ne'
  refine ⟨diff_on_diff_exists_lem_8.comp s hp2, fun W => ?_⟩
  have sumDef_264 := hL.2.2.1 (Space2 N) Real.log p s W hp2 diff_on_diff_exists_lem_8
  have h2 : deriv (deriv Real.log) (p s) = -((p s) ^ 2)⁻¹ := by
    rw [Real.deriv_log']; exact deriv_inv
  show derivDef_60 (Real.log ∘ p) s W ≤ _
  rw [sumDef_264, Real.deriv_log, h2]
  have h_step_hyp_24042 : derivDef_60 p s W ≤ (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 := by
    refine (le_abs_self _).trans ((deriv_norm_abs_le_lem (contDef l) hDs W).trans ?_)
    gcongr
    · exact norm_le_lem_752 l
    · exact (hB s hs).trans (le_max_left _ _)
  have hnl : 0 < ‖l‖ := norm_pos_iff.2 hl
  have h_eq_hyp_1262 : m * ‖l‖ ^ 2 ≤ p s := polynomial_rings_le_of_mvpoly_poly_lem_152 s hs l hl
  have hW := norm_le_lem_1186 W
  have hneg : -((p s) ^ 2)⁻¹ * ‖derivDef_8 (fun z => (p z : ℂ)) s W‖ ^ 2 ≤ 0 := by
    have : 0 ≤ ((p s) ^ 2)⁻¹ * ‖derivDef_8 (fun z => (p z : ℂ)) s W‖ ^ 2 := by positivity
    linarith
  have key : (p s)⁻¹ * derivDef_60 p s W ≤ (R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2 := by
    rw [inv_mul_le_iff₀ hps]
    refine h_step_hyp_24042.trans ?_
    have : (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 = (m * ‖l‖ ^ 2) * ((R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2) := by
      field_simp
    rw [this]
    gcongr
  have prop_fld_1538 : 0 ≤ (R : ℝ) ^ 2 * max B 0 / m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hW prop_fld_1538]

private theorem matrix_linear_exists_of_compact_matrix_lem (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) {N R : ℕ}
    {c : Space2 N → Fin R → Fin R → ℂ} {S : Set (Space2 N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ)
    (hhom : ∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) (hS : IsCompact S) (h0 : (0 : Space2 N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) (core_arithmetic_eq_lem_19180 : ∀ y, (Matrix.of (c y)).IsHermitian) :
    ∃ b ≥ 0, ∀ (X : ℂ → Space2 N) (η : ℂ → Space2 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → (∃ a : ℂ, a • X z ∈ S) →
        -b * matrixNormDef (X z) (deriv X z) ≤ derivDef_60 (fun t => Real.log (convexMeasureDef_116 (Matrix.of (c (X t))) (η t))) z 1 := by
  classical
  obtain ⟨M, prop_fld_1538, hM⟩ := matrix_log_ne_zero_of_compact_lem hL hc hS h0 hpos
  obtain ⟨AbelianHeightsNs490, h_coeff_hyp_4, h_eq_hyp_8532⟩ := matrix_linear_exists_of_compact_lem hS
  refine ⟨M * AbelianHeightsNs490, mul_nonneg prop_fld_1538 h_coeff_hyp_4, fun X η z hX hη h_ne_zero_hyp_1520 ⟨a, ha⟩ => ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact h0 (by simpa using ha)
  have hx₀ : X z ≠ 0 := by intro h; exact h0 (by simpa [h] using ha)
  have hcs : c (a • X z) = c (X z) := hhom a (X z) ha0
  have hnpos : 0 < matrixNormSumDef (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx₀
    exact Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩
  have hnx : (matrixNormSumDef (X z) : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  set κ : ℂ := star (X z) ⬝ᵥ deriv X z / (matrixNormSumDef (X z) : ℂ) with hκ
  let φ : ℂ → ℂ := fun t => star (X z) ⬝ᵥ X t / (matrixNormSumDef (X z) : ℂ)
  have h_step_hyp_53272 : φ z = 1 := by simp only [φ, core_arithmetic_ne_zero_lem_284]; exact div_self hnx
  have hφ : AnalyticAt ℂ φ z := (matrix_linear_eq_lem_7844 _ hX).div analyticAt_const hnx
  let Y : ℂ → Space2 N := fun t => (a / φ t) • X t
  have hY : AnalyticAt ℂ Y z := (analyticAt_const.div hφ (by rw [h_step_hyp_53272]; exact one_ne_zero)).smul hX
  have h_step_hyp_30768 : Y z = a • X z := by simp only [Y, h_step_hyp_53272, div_one]
  have h_diff_hyp_44 : HasDerivAt φ κ z := (has_deriv_eq_lem_88 _ hX.differentiableAt.hasDerivAt).div_const _
  have abs_exists_lem_270 : HasDerivAt (fun t => a / φ t) (-(a * κ)) z := by
    have := (h_diff_hyp_44.inv (by rw [h_step_hyp_53272]; exact one_ne_zero)).const_mul a
    simp only [div_eq_mul_inv]
    convert this using 1
    rw [h_step_hyp_53272]; ring
  have h_tot_deg_le_hyp_96 : deriv Y z = a • (deriv X z - κ • X z) := by
    refine (abs_exists_lem_270.smul hX.differentiableAt.hasDerivAt).deriv.trans ?_
    rw [h_step_hyp_53272, div_one, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  have h_step_hyp_6450 : matrixNormSumDef (deriv Y z) = matrixNormSumDef (a • X z) * matrixNormDef (X z) (deriv X z) := by
    rw [h_tot_deg_le_hyp_96]; exact matrix_linear_eq_lem_1260 hx₀ _ a
  set s := a • X z with hs
  set C₀ := Matrix.of (c s) with h_step_hyp_2766
  have hC₀ : C₀.PosDef := hpos s ha
  set ℓ := C₀ *ᵥ η z with h_step_hyp_52982
  set q₀ := convexMeasureDef_116 C₀ (η z) with h_step_hyp_63242
  have hq₀ : 0 < q₀ := matrix_linear_lt_of_matrix_lem_14 hC₀ h_ne_zero_hyp_1520
  have h_step_hyp_31218 : star ℓ ⬝ᵥ η z = (q₀ : ℂ) := matrix_linear_eq_of_matrix_lem_918 hC₀.isHermitian _
  have hℓ : ℓ ≠ 0 := by
    intro h
    have h' := h_step_hyp_31218
    rw [h, star_zero, zero_dotProduct] at h'
    exact hq₀.ne' (by exact_mod_cast h'.symm)
  have h_step_hyp_33308 : convexMeasureDef_116 C₀⁻¹ ℓ = q₀ := matrix_linear_eq_of_matrix_lem_326 hC₀ _
  obtain ⟨hK2, h_le_hyp_2772⟩ := hM s ha ℓ hℓ
  set K : Space2 N → ℝ := fun y => Real.log (convexMeasureDef_116 (Matrix.of (c y))⁻¹ ℓ) with hK
  let L : ℂ → Space2 1 := fun t _ => star ℓ ⬝ᵥ η t
  have h_step_hyp_24892 : ∀ t, matrixNormSumDef (L t) = ‖star ℓ ⬝ᵥ η t‖ ^ 2 := fun t => by simp [matrixNormSumDef, L]
  have h_step_hyp_54708 : AnalyticAt ℂ (fun t => star ℓ ⬝ᵥ η t) z := matrix_linear_eq_lem_7844 _ hη
  have h_mem_hyp_2302 : AnalyticAt ℂ L z := analyticAt_pi_iff.2 fun _ => h_step_hyp_54708
  have h_step_hyp_58444 : L z ≠ 0 := by
    intro h
    have := congrFun h 0
    simp only [L, h_step_hyp_31218, Pi.zero_apply] at this
    exact hq₀.ne' (by exact_mod_cast this)
  have h_step_hyp_44582 : matrixNormSumDef (L z) ≠ 0 := by rw [h_step_hyp_24892, h_step_hyp_31218]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (by exact_mod_cast hq₀.ne'))
  have hX2 : ContDiffAt ℝ 2 X z := hX.contDiffAt.restrict_scalars ℝ
  have h_step_hyp_33804 : ContDiffAt ℝ 2 η z := hη.contDiffAt.restrict_scalars ℝ
  have h_mem_hyp_2592 : ContDiffAt ℝ 2 Y z := hY.contDiffAt.restrict_scalars ℝ
  have hL2 : ContDiffAt ℝ 2 L z := h_mem_hyp_2302.contDiffAt.restrict_scalars ℝ
  have h_subset_hyp_160 : ContDiffAt ℝ 2 (fun t => c (X t)) z :=
    ((hc.contDiffAt (isOpen_compl_singleton.mem_nhds hx₀)).of_le (by norm_cast)).comp z hX2
  have norm_le_lem_540 := matrix_linear_eq_of_matrix_lem_1338 h_subset_hyp_160 h_step_hyp_33804
  have h_eq_hyp_7570 : convexMeasureDef_116 (Matrix.of (c (X z))) (η z) = q₀ := by rw [h_step_hyp_63242, h_step_hyp_2766, hcs]
  have hu2 : ContDiffAt ℝ 2 (fun t => Real.log (convexMeasureDef_116 (Matrix.of (c (X t))) (η t))) z :=
    (Real.contDiffAt_log.2 (by rw [h_eq_hyp_7570]; exact hq₀.ne')).comp z norm_le_lem_540
  have h_step_hyp_47862 : ContDiffAt ℝ 2 (fun w : Space2 1 => Real.log (matrixNormSumDef w)) (L z) :=
    (Real.contDiffAt_log.2 h_step_hyp_44582).comp _ cont_eq_lem_50.contDiffAt
  have hv₁ : ContDiffAt ℝ 2 (fun t => Real.log (matrixNormSumDef (L t))) z := h_step_hyp_47862.comp z hL2
  have h_step_hyp_24778 : ContDiffAt ℝ 2 K (Y z) := by rw [h_step_hyp_30768]; exact hK2
  have h_step_hyp_18352 : ContDiffAt ℝ 2 (fun t => K (Y t)) z := h_step_hyp_24778.comp z h_mem_hyp_2592
  have h_step_hyp_59522 : derivDef_60 (fun t => Real.log (matrixNormSumDef (L t))) z 1 = 0 := by
    have h := hL.2.1 ℂ (Space2 1) (fun w => Real.log (matrixNormSumDef w)) L z 1 h_step_hyp_47862 h_mem_hyp_2302
    rw [show (fun t => Real.log (matrixNormSumDef (L t))) = (fun w : Space2 1 => Real.log (matrixNormSumDef w)) ∘ L from rfl, h,
      (((hG 1 0).2 (L z) h_step_hyp_58444).2 _).1, matrix_linear_eq_zero_lem_1436]
  have h_step_hyp_23090 : derivDef_60 (fun t => K (Y t)) z 1 = derivDef_60 K s (deriv Y z) := by
    have h := hL.2.1 ℂ (Space2 N) K Y z 1 h_step_hyp_24778 hY
    rw [show (fun t => K (Y t)) = K ∘ Y from rfl, h, h_step_hyp_30768, fderiv_apply_one_eq_deriv]
  have hsub := core_arithmetic_eq_lem_21254 hv₁ h_step_hyp_18352 1
  beta_reduce at hsub
  have hPs : ∀ᶠ y in 𝓝 s, (Matrix.of (c y)).PosDef :=
    matrix_linear_eventually_of_cont_matrix_lem (hc.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds
      (fun h => h0 (h ▸ ha)))) core_arithmetic_eq_lem_19180 hC₀
  have h_tendsto_hyp_104 : Tendsto Y (𝓝 z) (𝓝 s) := h_step_hyp_30768 ▸ hY.continuousAt
  have h_eventually_hyp_206 : ∀ᶠ t in 𝓝 z, φ t ≠ 0 := hφ.continuousAt.eventually_ne (by rw [h_step_hyp_53272]; exact one_ne_zero)
  have h_mem_hyp_4368 : ∀ᶠ t in 𝓝 z, star ℓ ⬝ᵥ η t ≠ 0 :=
    h_step_hyp_54708.continuousAt.eventually_ne (by rw [h_step_hyp_31218]; exact_mod_cast hq₀.ne')
  have hle : ∀ᶠ t in 𝓝 z, Real.log (matrixNormSumDef (L t)) - K (Y t) ≤
      Real.log (convexMeasureDef_116 (Matrix.of (c (X t))) (η t)) := by
    filter_upwards [h_tendsto_hyp_104.eventually hPs, h_eventually_hyp_206, h_mem_hyp_4368] with t h_step_hyp_29500 hφt hdt
    have hct : c (X t) = c (Y t) := (hhom (a / φ t) (X t) (div_ne_zero ha0 hφt)).symm
    have h_eq_hyp_9016 := norm_sum_le_lem_128 h_step_hyp_29500 ℓ (η t)
    have h_step_hyp_53576 : 0 < convexMeasureDef_116 (Matrix.of (c (Y t)))⁻¹ ℓ := matrix_linear_lt_of_matrix_lem_14 h_step_hyp_29500.inv hℓ
    have hn : 0 < ‖star ℓ ⬝ᵥ η t‖ ^ 2 := by have := norm_pos_iff.2 hdt; positivity
    simp only [hK]
    rw [hct, h_step_hyp_24892, ← Real.log_div hn.ne' h_step_hyp_53576.ne']
    exact Real.log_le_log (div_pos hn h_step_hyp_53576) ((div_le_iff₀ h_step_hyp_53576).2 h_eq_hyp_9016)
  have heq : Real.log (matrixNormSumDef (L z)) - K (Y z) = Real.log (convexMeasureDef_116 (Matrix.of (c (X z))) (η z)) := by
    simp only [hK]
    rw [h_step_hyp_24892, h_step_hyp_31218, h_step_hyp_30768, ← h_step_hyp_2766, h_step_hyp_33308, h_eq_hyp_7570, Complex.norm_real, Real.norm_of_nonneg hq₀.le,
      Real.log_pow]
    push_cast; ring
  have hcmp := core_arithmetic_le_lem_6020 hu2 (hv₁.sub h_step_hyp_18352) hle heq 1
  have h_step_hyp_43902 : 0 ≤ matrixNormDef (X z) (deriv X z) := (((hG N 0).2 (X z) hx₀).2 _).2.1
  have h_eq_hyp_5872 : matrixNormSumDef s ≤ AbelianHeightsNs490 := h_eq_hyp_8532 s ha
  have hKW := h_le_hyp_2772 (deriv Y z)
  rw [hsub, h_step_hyp_59522, h_step_hyp_23090] at hcmp
  rw [h_step_hyp_6450] at hKW
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_eq_hyp_5872 prop_fld_1538) h_step_hyp_43902]

theorem matrix_linear_eq_lem_2554 : IsCoreArithmeticEqPred926 := by
  unfold IsCoreArithmeticEqPred926 IsCompactMatrixDerivExistsPred
  intro hL hG N R c S hc hhom hS h0 hpos
  have hij : ∀ i j, ContDiffOn ℝ ∞ (fun y => c y i j) {0}ᶜ := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hc i) j
  obtain ⟨b, hb, h_le_hyp_12828⟩ := matrix_linear_exists_of_compact_matrix_lem (c := fun y i j => (c y i j + star (c y j i)) / 2)
    hL hG (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ((hij i j).add (Complex.conjCLE.contDiff.comp_contDiffOn (hij j i))).div_const 2)
    (fun a y ha => by simp only [hhom a y ha]) hS h0
    (fun y hy => by
      convert hpos y hy using 2
      ext i j
      have := (hpos y hy).isHermitian.apply i j
      simp only [Matrix.of_apply] at this ⊢
      rw [this]; ring)
    (fun y => Matrix.IsHermitian.ext fun i j => by
      simp only [Matrix.of_apply, star_div₀, star_add, star_star, star_ofNat]; ring)
  refine ⟨b, hb, fun X η z hX hη h_ne_zero_hyp_1520 h_mem_hyp_1612 => ?_⟩
  have hq : ∀ t, convexMeasureDef_116 (Matrix.of fun i j => (c (X t) i j + star (c (X t) j i)) / 2) (η t) =
      convexMeasureDef_116 (Matrix.of (c (X t))) (η t) := fun t => matrix_eq_lem_1032 _ _
  simpa only [hq] using h_le_hyp_12828 X η z hX hη h_ne_zero_hyp_1520 h_mem_hyp_1612

end Arithmetic2.Hyperbolic
