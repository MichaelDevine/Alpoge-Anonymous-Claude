import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.MatrixLinearNs2100

open Arithmetic2.Hyperbolic

variable {N n : ℕ}

private lemma matrix_linear_eq_lem_12326 {f g h : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (hh : ContDiffAt ℝ 2 h z) (a b : ℝ) (v : ℂ) :
    derivDef_60 (fun t => a * f t - b * g t + h t) z v = a * derivDef_60 f z v - b * derivDef_60 g z v + derivDef_60 h z v := by
  have hd : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ h t := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp), hh.eventually (by simp)] with t h1 h2 h3
    exact ⟨h1.differentiableAt (by norm_num), h2.differentiableAt (by norm_num),
      h3.differentiableAt (by norm_num)⟩
  have heq : fderiv ℝ (fun t => a * f t - b * g t + h t) =ᶠ[𝓝 z]
      fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t := by
    filter_upwards [hd] with t ⟨h1, h2, h3⟩
    exact (((h1.hasFDerivAt.const_mul a).sub (h2.hasFDerivAt.const_mul b)).add h3.hasFDerivAt).fderiv
  have hF : ∀ {k : ℂ → ℝ}, ContDiffAt ℝ 2 k z → DifferentiableAt ℝ (fderiv ℝ k) z := fun hk =>
    (hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold derivDef_60
  have h2 : fderiv ℝ (fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t) z =
      a • fderiv ℝ (fderiv ℝ f) z - b • fderiv ℝ (fderiv ℝ g) z + fderiv ℝ (fderiv ℝ h) z :=
    ((((hF hf).hasFDerivAt.const_smul a).sub ((hF hg).hasFDerivAt.const_smul b)).add (hF hh).hasFDerivAt).fderiv
  rw [heq.fderiv_eq, h2]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

private lemma matrix_linear_eq_lem_11702 {k : ℕ} {B : ℂ → Fin k → Space2 N} {z : ℂ} (hB : ContDiffAt ℝ 2 B z) :
    ContDiffAt ℝ 2 (fun t => matrixMatrixDef_4 (B t)) z := by
  have hc : ∀ a i, ContDiffAt ℝ 2 (fun t => B t a i) z := fun a i =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hB a) i
  have hs : ∀ a i, ContDiffAt ℝ 2 (fun t => star (B t a i)) z := fun a i =>
    (Complex.conjCLE.contDiff.contDiffAt).comp z (hc a i)
  have hm : ∀ a b, ContDiffAt ℝ 2 (fun t => star (B t a) ⬝ᵥ B t b) z := fun a b => by
    simp only [dotProduct, Pi.star_apply]
    exact ContDiffAt.sum fun i _ => (hs a i).mul (hc b i)
  unfold matrixMatrixDef_4
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  refine (Complex.reCLM.contDiff.contDiffAt).comp z (ContDiffAt.sum fun σ _ => ?_)
  exact contDiffAt_const.mul (contDiffAt_prod fun i _ => hm _ _)

private lemma tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private lemma log_eq_lem_40 {y : Space2 N} (hy : y ≠ 0) : ContDiffAt ℝ 2 (fun w => Real.log (matrixNormSumDef w)) y := by
  have h : ContDiffAt ℝ 2 (fun w : Space2 N => matrixNormSumDef w) y := by
    unfold matrixNormSumDef
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 contDiffAt_id i).norm_sq (𝕜 := ℂ)
  exact h.log (tensor_liouville_lt_lem_26 hy).ne'

theorem deriv_eq_lem_602 (hL : IsMatrixExistsPred148) (h_eq_hyp_4872 : CoreArithmeticStruct482) (C : MatrixLinearClassesNs N n) (δ : ℝ) {φ : Space2 N → ℝ}
    (hφ : IsMatrixLinearNeZeroPred2 φ) (X : ℂ → Space2 N) (B : ℂ → Fin (n + 1) → Space2 N) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hB : AnalyticAt ℂ B z) (hF : ∀ᶠ t in 𝓝 z, C.IsFrame (X t) (B t)) :
    ContDiffAt ℝ 2 (fun t => logDef_16 δ φ (X t) (B t)) z ∧
      derivDef_60 (fun t => logDef_16 δ φ (X t) (B t)) z 1 = C.sum_eq_lem_32 δ φ (X z) (deriv X z) := by
  have hF0 := hF.self_of_nhds
  have h_eq_hyp_8498 : X z ≠ 0 := hF0.1.1
  have hXR : ContDiffAt ℝ 2 X z := (hX.contDiffAt (n := 2)).restrict_scalars ℝ
  have h_discr_finrank_eq_hyp_2 : ContDiffAt ℝ 2 B z := (hB.contDiffAt (n := 2)).restrict_scalars ℝ
  have h_step_hyp_9926 : 0 < matrixMatrixDef_4 (B z) := ((h_eq_hyp_4872 N (n + 1)).1 (B z)).2.1.2 hF0.2.2
  have h1 : ContDiffAt ℝ 2 (fun t => Real.log (matrixMatrixDef_4 (B t))) z := (matrix_linear_eq_lem_11702 h_discr_finrank_eq_hyp_2).log h_step_hyp_9926.ne'
  have diff_on_diff_exists_lem_8 : ContDiffAt ℝ 2 (fun w => Real.log (matrixNormSumDef w)) (X z) := log_eq_lem_40 h_eq_hyp_8498
  have h2 : ContDiffAt ℝ 2 (fun t => Real.log (matrixNormSumDef (X t))) z := diff_on_diff_exists_lem_8.comp z hXR
  have hφ2 : ContDiffAt ℝ 2 φ (X z) :=
    (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds h_eq_hyp_8498)).of_le (by simp)
  have h3 : ContDiffAt ℝ 2 (fun t => φ (X t)) z := hφ2.comp z hXR
  have h_eq_hyp_8346 : (fun t => logDef_16 δ φ (X t) (B t)) = fun t =>
      (1 + δ) * Real.log (matrixMatrixDef_4 (B t)) - ((n : ℝ) + 1 - δ) * Real.log (matrixNormSumDef (X t)) + φ (X t) := rfl
  refine ⟨?_, ?_⟩
  · rw [h_eq_hyp_8346]
    exact ((contDiffAt_const.mul h1).sub (contDiffAt_const.mul h2)).add h3
  · rw [h_eq_hyp_8346, matrix_linear_eq_lem_12326 h1 h2 h3]
    have e1 := C.artin_galois_prop_lem_800.2.2 X B z hX hB hF
    have e2 : derivDef_60 (fun t => Real.log (matrixNormSumDef (X t))) z 1 = matrixNormDef (X z) (deriv X z) := by
      rw [show (fun t => Real.log (matrixNormSumDef (X t))) = (fun w => Real.log (matrixNormSumDef w)) ∘ X from rfl,
        hL.2.1 ℂ (Space2 N) _ X z 1 diff_on_diff_exists_lem_8 hX]
      exact (((h_eq_hyp_4872 N 0).2 (X z) h_eq_hyp_8498).2 _).1
    have matrix_linear_eq_lem_9940 : derivDef_60 (fun t => φ (X t)) z 1 = derivDef_60 φ (X z) (deriv X z) := by
      rw [show (fun t => φ (X t)) = φ ∘ X from rfl, hL.2.1 ℂ (Space2 N) _ X z 1 hφ2 hX]
      rfl
    rw [e1, e2, matrix_linear_eq_lem_9940]
    rfl

end Arithmetic2.Hyperbolic.MatrixLinearNs2100
