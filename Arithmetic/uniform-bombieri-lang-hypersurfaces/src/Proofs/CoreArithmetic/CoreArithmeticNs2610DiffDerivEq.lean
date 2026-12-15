import Proofs.ConvexMeasure.HyperbolicMatrixNormSum

noncomputable section

open Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.CoreArithmeticNs2610

open Arithmetic2.Hyperbolic

variable {n : ℕ}

private lemma diff_deriv_eq_lem_18 {B : Space2 n → ℂ} (hB : ContDiff ℝ ∞ B) (w : Space2 n) :
    Differentiable ℝ (fun z => fderiv ℝ B z w) :=
  ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).clm_apply (differentiable_const w)

private lemma deriv_eq_lem_74 {B : Space2 n → ℂ} (hB : ContDiff ℝ ∞ B) (y w a : Space2 n) :
    fderiv ℝ (fun z => fderiv ℝ B z w) y a = fderiv ℝ (fderiv ℝ B) y a w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ B) y :=
    ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

private lemma deriv_eq_of_diff_lem_40 {f g : Space2 n → ℂ} {y : Space2 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : Space2 n) :
    fderiv ℝ (fun z => (f z + c * g z) / 2) y a = (fderiv ℝ f y a + c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z + c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.add (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma deriv_eq_of_diff_lem_24 {f g : Space2 n → ℂ} {y : Space2 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : Space2 n) :
    fderiv ℝ (fun z => (f z - c * g z) / 2) y a = (fderiv ℝ f y a - c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z - c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.sub (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma diff_eq_lem_126 {B : Space2 n → ℂ} (hB : ContDiff ℝ ∞ B) (u : Space2 n) :
    Differentiable ℝ (fun z => derivDef_8 B z u) := by
  have h1 := diff_deriv_eq_lem_18 hB u
  have h2 := diff_deriv_eq_lem_18 hB (I • u)
  unfold derivDef_8
  fun_prop

private lemma diff_eq_lem_88 {B : Space2 n → ℂ} (hB : ContDiff ℝ ∞ B) (v : Space2 n) :
    Differentiable ℝ (fun z => derivDef_32 B z v) := by
  have h1 := diff_deriv_eq_lem_18 hB v
  have h2 := diff_deriv_eq_lem_18 hB (I • v)
  unfold derivDef_32
  fun_prop

theorem core_arithmetic_eq_lem_13746 {B : Space2 n → ℂ} (hB : ContDiff ℝ ∞ B) (y u v : Space2 n) :
    derivDef_32 (fun z => derivDef_8 B z u) y v = derivDef_8 (fun z => derivDef_32 B z v) y u := by
  have hs := (hB.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  have h1 := diff_deriv_eq_lem_18 hB u y
  have h2 := diff_deriv_eq_lem_18 hB (I • u) y
  have h3 := diff_deriv_eq_lem_18 hB v y
  have h4 := diff_deriv_eq_lem_18 hB (I • v) y
  simp only [derivDef_32, derivDef_8]
  rw [deriv_eq_of_diff_lem_24 h1 h2, deriv_eq_of_diff_lem_24 h1 h2, deriv_eq_of_diff_lem_40 h3 h4, deriv_eq_of_diff_lem_40 h3 h4]
  simp only [deriv_eq_lem_74 hB]
  rw [hs v u, hs v (I • u), hs (I • v) u, hs (I • v) (I • u)]
  ring

theorem core_arithmetic_eq_lem_23108 {P B : Space2 n → ℂ} (hP : ContDiff ℝ ∞ P) (hB : ContDiff ℝ ∞ B)
    (y u v : Space2 n) :
    derivDef_32 (fun z => derivDef_8 B z u - derivDef_8 P z u * B z) y v =
      derivDef_8 (fun z => derivDef_32 B z v) y u - derivDef_8 P y u * derivDef_32 B y v - derivDef_32 (fun z => derivDef_8 P z u) y v * B y := by
  have h_ne_zero_hyp_2002 := diff_eq_lem_126 hB u y
  have h_val_hyp_196 := diff_eq_lem_126 hP u y
  have h_step_hyp_16512 := (hB.differentiable (by simp)) y
  rw [← core_arithmetic_eq_lem_13746 hB]
  unfold derivDef_32
  have h : HasFDerivAt (fun z => derivDef_8 B z u - derivDef_8 P z u * B z) _ y :=
    h_ne_zero_hyp_2002.hasFDerivAt.sub (h_val_hyp_196.hasFDerivAt.mul h_step_hyp_16512.hasFDerivAt)
  rw [h.fderiv]
  simp
  ring

theorem core_arithmetic_eq_lem_22540 {φ : Space2 n → ℝ} {B : Space2 n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hB : ContDiff ℝ ∞ B)
    (y u v : Space2 n) :
    derivDef_32 (fun z => derivDef_8 B z u - derivDef_8 (fun x => (φ x : ℂ)) z u * B z) y v =
      derivDef_8 (fun z => derivDef_32 B z v) y u - derivDef_8 (fun x => (φ x : ℂ)) y u * derivDef_32 B y v -
        derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z u) y v * B y :=
  core_arithmetic_eq_lem_23108 (ofRealCLM.contDiff.comp hφ) hB y u v

end Arithmetic2.Hyperbolic.CoreArithmeticNs2610
